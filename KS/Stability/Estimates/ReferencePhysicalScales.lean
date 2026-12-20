import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KS.Stability

/-- 7441's medium-scale flank and its amplitude floor determine one
derivative frequency and one relative small factor. These identities
are used before choosing the base stopping threshold. -/
theorem reference_physical_scales (M c d : ℝ) (hM : 1 ≤ M)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (j : ℕ) (hj : 1 ≤ j) :
    let r := M^(-1/3+d)
    let K := M^(1-c)
    let k := M^(1/3+c)
    let ε := M^(-d)
    K ≤ M ∧ 0 < k ∧ 0 < ε ∧ ε ≤ 1 ∧
      M/K*r⁻¹ = k*ε ∧
      M*(r⁻¹)^j/(K*k^j) ≤ ε ∧
      M^(1+(j : ℝ)/3)/(K*k^j) ≤ 1 := by
  dsimp only
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hrw (p : ℝ) (n : ℕ) : (M^p)^n = M^(p*(n : ℝ)) := by
    rw [← Real.rpow_natCast (M^p) n,← Real.rpow_mul hM0.le]
  have hN : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hK : M^(1-c) ≤ M := by
    nth_rw 2 [← Real.rpow_one M]
    exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  refine ⟨hK,Real.rpow_pos_of_pos hM0 _,Real.rpow_pos_of_pos hM0 _,?_,?_,?_,?_⟩
  · rw [← Real.rpow_zero M]
    exact Real.rpow_le_rpow_of_exponent_le hM (neg_nonpos.mpr hd)
  · conv_lhs => lhs; lhs; rw [← Real.rpow_one M]
    rw [← Real.rpow_sub hM0,← Real.rpow_neg hM0.le,
      ← Real.rpow_add hM0,← Real.rpow_add hM0]
    congr 1
    ring
  · have hInv : (M^(-1/3+d))⁻¹ = M^(1/3-d) := by
      rw [← Real.rpow_neg hM0.le]
      congr 1
      ring
    rw [hInv,hrw,hrw]
    have he : M*M^((1/3-d)*(j : ℝ)) = M^(1+(1/3-d)*(j : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one M]
      rw [← Real.rpow_add hM0]
    rw [he,← Real.rpow_add hM0,← Real.rpow_sub hM0]
    exact Real.rpow_le_rpow_of_exponent_le hM (by
      nlinarith only [mul_nonneg hd (sub_nonneg.mpr hN),mul_nonneg hc (sub_nonneg.mpr hN)])
  · rw [hrw,← Real.rpow_add hM0,← Real.rpow_sub hM0]
    conv_rhs => rw [← Real.rpow_zero M]
    exact Real.rpow_le_rpow_of_exponent_le hM (by
      nlinarith only [mul_nonneg hc (sub_nonneg.mpr hN)])


end KS.Stability
