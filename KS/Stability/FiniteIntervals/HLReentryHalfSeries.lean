import KS.Stability.FiniteIntervals.HLFirstUnitScales
open Finset
namespace KS.Stability
theorem finite_HL_reentry_half_series (n : ℕ) :
    (∑ i∈range n,(1/2:ℝ)^i)≤2 := by
  have eq (m : ℕ) : (∑ i∈range m,(1/2:ℝ)^i)+2*(1/2:ℝ)^m=2 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ,pow_succ]; linarith only [ih]
  linarith only [eq n,pow_nonneg (by norm_num : (0:ℝ)≤1/2) n]
end KS.Stability
