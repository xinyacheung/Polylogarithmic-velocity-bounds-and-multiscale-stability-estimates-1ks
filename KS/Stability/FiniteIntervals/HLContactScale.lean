import KS.Stability.FiniteIntervals.HLBarrierTangent
open Set
namespace KS.Stability
/-- Uniform cap scale at either endpoint from the actual barrier slope.
The radius shrinks with the smaller true time margin while D² times the
radius retains the same positive lower bound. -/
theorem finite_HL_contact_scale {a b t A B M E : ℝ} (ht : t∈Ioo a b)
    (hA : 0<A) (hB : 0≤B) :
    let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
    let C := 4*(1+M^2)+2*E
    let r := min (t-a) (b-t)/C
    D≤E → 0<r ∧ 4*r≤t-a ∧ 4*r≤b-t ∧
      (2*(1+M^2)+A/Real.sqrt (b-t))/(b-t)≤1/(2*r) ∧ A^2/C≤D^2*r := by
  intro D C r de
  have lp := sub_pos.mpr ht.1
  have rp := sub_pos.mpr ht.2
  have left : 0≤A/Real.sqrt (t-a) := by positivity
  have right : 0≤A/Real.sqrt (b-t) := by positivity
  have d₁ : A/Real.sqrt (t-a)≤D := by dsimp [D]; linarith
  have d₂ : A/Real.sqrt (b-t)≤D := by dsimp [D]; linarith
  have ep : 0≤E := right.trans (d₂.trans de)
  have hc : 4≤C := by dsimp [C]; nlinarith only [sq_nonneg M,ep]
  have cp : 0<C := by linarith
  have rpos : 0<r := div_pos (lt_min lp rp) cp
  have scale : r*C=min (t-a) (b-t) := div_mul_cancel₀ _ cp.ne'
  have small := mul_le_mul_of_nonneg_left hc rpos.le
  rw [scale,mul_comm r 4] at small
  refine ⟨rpos,small.trans (min_le_left ..),small.trans (min_le_right ..),?_,?_⟩
  · have c₂ : 2*(2*(1+M^2)+A/Real.sqrt (b-t))≤C := by dsimp [C]; linarith only [d₂,de]
    have bd := (mul_le_mul_of_nonneg_left c₂ rpos.le).trans (scale.le.trans (min_le_right ..))
    apply (div_le_div_iff₀ rp (by positivity : 0<2*r)).mpr
    linarith only [bd]
  · have pick : A/Real.sqrt (min (t-a) (b-t))≤D := by
      rcases le_total (t-a) (b-t) with h|h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have mp := lt_min lp rp
    have root := Real.sqrt_pos.mpr mp
    have H := (div_le_iff₀ root).mp pick
    have Hsq : A^2 ≤ D^2*min (t-a) (b-t) := by
      have hh := mul_self_le_mul_self hA.le H
      calc A^2 ≤ (D*Real.sqrt (min (t-a) (b-t)))^2 := by simpa only [pow_two] using hh
           _ = _ := by rw [mul_pow,Real.sq_sqrt mp.le]
    exact (div_le_iff₀ cp).mpr (by rw [mul_assoc,scale]; exact Hsq)
end KS.Stability
