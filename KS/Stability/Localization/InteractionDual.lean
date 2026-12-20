import KS.Stability.Localization.BandSupBound
import KS.Stability.Localization.DyadicActualSlice
open Set MeasureTheory
namespace KS.Stability
/-- Homogeneous finite test charges permit fixed weights without dividing
by their norm, including the zero vector. -/
theorem local_interaction_weight_sum {ι : Type*} (s : Finset ι) (c h : ι→ℝ) {M : ℝ} (mp : 0≤M)
    (bound : (∑ i∈s,(h i)^2)≤M^2) :
    (∑ i∈s,c i*h i)≤Real.sqrt (∑ i∈s,(c i)^2)*M := by
  apply (Real.sum_mul_le_sqrt_mul_sqrt s c h).trans
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨mp,bound⟩) (Real.sqrt_nonneg _)
/-- An actual nonnegative increment family is recovered from estimates for
every fixed positively weighted finite combination, after time integration. -/
theorem local_interaction_weight_recover {ι : Type*} (s : Finset ι) (q : ι→ℝ) {M : ℝ}
    (mp : 0≤M) (qp : ∀ i∈s,0≤q i)
    (paid : ∀ c : ι→ℝ,(∀ i∈s,0≤c i) → (∑ i∈s,c i*q i)≤Real.sqrt (∑ i∈s,(c i)^2)*M) :
    (∑ i∈s,(q i)^2)≤M^2 := by
  let S := ∑ i∈s,(q i)^2
  have sp : 0≤S := Finset.sum_nonneg (fun i _ => sq_nonneg (q i))
  have p := paid q qp
  simp only [←sq] at p
  change S≤Real.sqrt S*M at p
  have r := Real.sq_sqrt sp
  have r0 := Real.sqrt_nonneg S
  by_cases z : Real.sqrt S=0
  · rw [z] at r; nlinarith only [r,sq_nonneg M]
  · have rp := lt_of_le_of_ne r0 (Ne.symm z)
    have h : Real.sqrt S≤M := (mul_le_mul_iff_right₀ rp).mp (by nlinarith only [r,p])
    change S≤M^2
    nlinarith only [mul_le_mul h h r0 mp,r]
end KS.Stability