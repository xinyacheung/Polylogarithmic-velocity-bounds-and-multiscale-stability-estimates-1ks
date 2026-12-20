import KS.Stability.Clamped.GreenTrace
import KS.Stability.Clamped.AdjointForce
import KS.Stability.Clamped.Separable
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability
variable {T D : ℝ≥0}
def windowInclusion (s : ℝ) (hs : 0 ≤ s) (hD : s+D.val ≤ T.val) :
    C(TimeInterval D,TimeInterval T) :=
  ⟨fun t => ⟨s+t.val,add_nonneg hs t.property.1,(add_le_add_right t.property.2 s).trans hD⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

theorem green_trace_restart (s : ℝ) (hs : 0 ≤ s) (hD : s+D.val ≤ T.val)
    {A : GreenFamily T} {w : TimeInterval T → CellL2} {f : CellL2}
    (h : GreenTrace A w f) :
    let j := windowInclusion s hs hD
    GreenTrace (A.comp j) (fun t => w (j t)) (w (j ⟨0,le_rfl,D.property⟩)) := by
  intro j
  let z : TimeInterval D := ⟨0,le_rfl,D.property⟩
  let v := fun t => w (j t)
  let A' := A.comp j
  obtain ⟨B,hB,hb⟩ := h.bounded
  have hw (q : CellL2) : Continuous (fun t => inner ℝ (v t) q) :=
    (h.weakContinuous q).comp j.continuous
  let : SecondCountableTopology CellL2 := cell_second_countable
  obtain ⟨_,hI⟩ := adjoint_force A' (fun r => v (projIcc 0 D.val D.property r))
    (fun q => (hw q).comp continuous_projIcc) B (fun r => hb _)
  refine ⟨rfl,hw,⟨B,hB,fun t => hb _⟩,hI,fun t => ?_⟩
  have h₁ := h.equation (j t)
  have h₀ := h.equation (j z)
  have hj : (j z).val=s := by change s+0=s; rw [add_zero]
  rw [hj] at h₀
  change _=∫ r in (0:ℝ)..(s+t.val),greenForce A w r at h₁
  have hDiff := congrArg₂ (·-·) h₁ h₀
  rw [intervalIntegral.integral_interval_sub_left (h.integrable ..) (h.integrable ..)] at hDiff
  have heq : ∫ r in (0:ℝ)..t.val,greenForce A' v r =
      ∫ r in s..(s+t.val),greenForce A w r := by
    calc
      _ = ∫ r in (0:ℝ)..t.val,greenForce A w (s+r) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le t.property.1] at hr
        have hrD : r ∈ Icc 0 D.val := ⟨hr.1,hr.2.trans t.property.2⟩
        have hrT : s+r ∈ Icc 0 T.val := (j ⟨r,hrD⟩).property
        simp only [greenForce,projIcc_of_mem D.property hrD,projIcc_of_mem T.property hrT]; rfl
      _ = _ := by simpa only [add_zero] using
          (intervalIntegral.integral_comp_add_left (f := greenForce A w) (a := (0:ℝ)) (b := t.val) s)
  change _=∫ r in (0:ℝ)..t.val,greenForce A' v r
  rw [heq,← hDiff]; abel

end KS.Stability
