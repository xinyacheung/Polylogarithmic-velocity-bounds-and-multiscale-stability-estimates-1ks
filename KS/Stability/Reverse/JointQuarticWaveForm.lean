import KS.Stability.Reverse.JointTravelingWaveSlots
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On the certified wave range the capped smooth profile coincides identically
with the actual quartic Ritz weight, including all its differentiated slots. -/
theorem reverse_joint_quartic_wave_form {r₀ r₁ : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (Φ : ℝ → ℝ) (cΦ : ContDiff ℝ 4 Φ) (range : ∀ x,|Φ x|≤r₀)
    (z : ℝ) (wave : iteratedDeriv 4 Φ z+Φ z*deriv Φ z=0) :
    let w := fun x => 1-3*(Φ x)^4/20
    let X : Fin 7 → ℝ := ![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z,1,0]
    frozenWaveSlots (flankReferenceProfile r₀ r₁) X=
      (w z,-2*iteratedDeriv 2 w z,(iteratedDeriv 4 w z-deriv (w*Φ) z)/2) := by
  intro w X
  have eq : (fun y => flankReferenceProfile r₀ r₁ (Φ y))=w :=
    funext (fun x => flankReferenceProfile_on_core h₀ h₁ (range x))
  have J := reverse_joint_traveling_wave_slots (flankReferenceProfile r₀ r₁) Φ
    ((flankReferenceProfile_contDiff _ _).of_le (by simp)) cΦ 0 z (by simpa only [zero_mul,add_zero] using wave)
  dsimp only at J
  rw [eq] at J
  simpa only [flankReferenceProfile_on_core h₀ h₁ (range z),zero_mul,zero_add,add_zero,neg_mul] using J
end KS.Stability
