import KS.Stability.Reverse.ActualPhysicalTimeEnergy
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- An age density identified almost everywhere gives an integrable physical
density and an exact endpoint balance on the oppositely oriented slab. -/
theorem reverse_physical_time_assembly (S F : ℝ → ℝ) (s T a h D : ℝ)
    (ah : a≤h) (hs : IntervalIntegrable S volume a h)
    (ends : D=∫ t in (s+T-h)..(s+T-a),S (s+T-t))
    (eq : ∀ᵐ r ∂volume.restrict (Ioc a h),S r=F (s+T-r)) :
    IntervalIntegrable F volume (s+T-h) (s+T-a) ∧ D=∫ t in (s+T-h)..(s+T-a),F t := by
  let τ := fun r : ℝ => s+T-r
  have tau (x : ℝ) : τ (τ x)=x := by dsimp only [τ];ring
  have IF : IntervalIntegrable (fun r => F (τ r)) volume a h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ah).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le ah).1 hs).congr eq)
  have RF := IF.comp_sub_left (s+T)
  have i₁ : s+T-a=τ a := rfl
  have i₂ : s+T-h=τ h := rfl
  have i₃ : (fun r => F (τ (s+T-r)))=F := funext (fun x => congrArg F (tau x))
  have physical : IntervalIntegrable F volume (τ h) (τ a) := by
    change IntervalIntegrable (fun r => F (τ (s+T-r))) volume (s+T-a) (s+T-h) at RF
    rw [i₃] at RF
    exact RF.symm
  have eqI : (∫ r in a..h,S r)=(∫ r in a..h,F (τ r)) := by
    rw [intervalIntegral.integral_of_le ah,intervalIntegral.integral_of_le ah]
    exact integral_congr_ae eq
  have A := intervalIntegral.integral_comp_sub_left (a := τ h) (b := τ a) S (s+T)
  have B := intervalIntegral.integral_comp_sub_left (a := a) (b := h) F (s+T)
  change (∫ r in τ h..τ a,S (τ r))=∫ r in τ (τ a)..τ (τ h),S r at A
  simp only [tau] at A
  exact ⟨physical,ends.trans (A.trans (eqI.trans B))⟩
end KS.Stability
