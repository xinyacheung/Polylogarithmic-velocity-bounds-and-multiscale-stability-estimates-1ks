import KS.Stability.ShockProfiles.SeriesActualRecursion
open Finset
namespace KS.Stability
/-- The two equal mixed terms at degree two have a different divisor
from either pure mode. Keeping the three bins separate gives the
necessary starting gain. -/
theorem shock_series_quadratic_row (ε : ℝ) (z : ℂ)
    (divisors : ∀ k : Fin 3,(if k.val=1 then (19/5:ℝ) else 13)≤‖shockDen ε z 1 k‖) :
    shockRowMass (shockCoefficients ε z) 0=1 ∧
    shockRowMass (shockCoefficients ε z) 1≤1/5 := by
  let u := shockCoefficients ε z
  have one (k : Fin 2) : u 0 k=1 := by rw [show u 0 k=shockCoefficients ε z 0 k from rfl,shockCoefficients,ite_eq_left rfl]
  have two (k : Fin 3) : u 1 k=(if k.val=1 then (2:ℂ) else 1)/shockDen ε z 1 k := by
    change shockCoefficients ε z 1 k=_
    rw [shockCoefficients]
    fin_cases k <;> norm_num [Fin.sum_univ_succ,shockBin,show shockCoefficients ε z 0=(fun _=>1) from funext one] <;> norm_num [shockCoefficients]
  have cost (k : Fin 3) : ‖u 1 k‖≤(if k.val=1 then 2/(19/5:ℝ) else 1/13) := by
    rw [two,norm_div]
    have h := divisors k
    by_cases q : k.val=1
    · simp only [q,ite_true,Complex.norm_ofNat] at h ⊢
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
    · simp only [q,ite_false,norm_one] at h ⊢
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h
  constructor
  · change (∑ k : Fin 2,‖u 0 k‖)*(1/2:ℝ)^1=1
    simp [one]
  · change (∑ k : Fin 3,‖u 1 k‖)*(1/2:ℝ)^2≤1/5
    apply (mul_le_mul_of_nonneg_right (sum_le_sum (fun k _ => cost k)) (by norm_num : 0≤(1/2:ℝ)^2)).trans
    norm_num [Fin.sum_univ_succ]

end KS.Stability
