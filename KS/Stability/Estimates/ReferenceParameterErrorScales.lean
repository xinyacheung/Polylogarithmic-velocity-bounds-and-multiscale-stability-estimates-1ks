import KS.Stability.Estimates.ReferencePhysicalScales

namespace KS.Stability

/-- Fixed physical rates for the actual parameter errors. The material
error has the weaker exponent c, the second jet has 2c and the fourth
jet has 4c. All comparisons use M ≥ 1 and c ≥ 0. -/
theorem reference_parameter_error_scales (M c d C : ℝ)
    (hM : 1 ≤ M) (hc : 0 ≤ c) (_hC : 0 ≤ C) :
    let k := M^(1/3+c)
    let e := C*M^(-d)
    e*k^2 = C*M^(2/3+2*c-d) ∧ e*k^4 = C*M^(4/3+4*c-d) ∧
    M^(2/3+2*c-d) ≤ M^(4/3+4*c-d) ∧ M^(4/3+c-d) ≤ M^(4/3+4*c-d) := by
  dsimp only
  have hp := (zero_lt_one.trans_le hM).le
  have hp' := zero_lt_one.trans_le hM
  have hh (n : ℕ) : C*M^(-d)*(M^(1/3+c))^n = C*M^(-d+(1/3+c)*(n : ℝ)) := by
    rw [← Real.rpow_natCast (M^(1/3+c)) n,← Real.rpow_mul hp,mul_assoc,← Real.rpow_add hp']
  refine ⟨?_,?_,Real.rpow_le_rpow_of_exponent_le hM (by linarith),
    Real.rpow_le_rpow_of_exponent_le hM (by linarith)⟩
  · rw [hh]
    congr 2
    push_cast
    ring
  · rw [hh]
    congr 2
    push_cast
    ring

/-- The uniform small-parameter threshold can be chosen before the
physical window, with no bound on its observation time. -/
theorem reference_parameter_threshold (C d : ℝ) (hC : 1 ≤ C) (hd : 0 < d) :
    ∃ m : ℝ, 1 ≤ m ∧ ∀ M : ℝ, m ≤ M → C*M^(-d) ≤ 1 := by
  refine ⟨C^(d⁻¹),Real.one_le_rpow hC (inv_nonneg.mpr hd.le),?_⟩
  intro M hM
  have hM₀ : 0 < M := zero_lt_one.trans_le ((Real.one_le_rpow hC (inv_nonneg.mpr hd.le)).trans hM)
  have hc : C ≤ M^d := by
    calc
      C = (C^(d⁻¹))^d := (Real.rpow_inv_rpow (zero_le_one.trans hC) hd.ne').symm
      _ ≤ M^d := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hC) _) hM hd.le
  rw [Real.rpow_neg hM₀.le,← div_eq_mul_inv]
  exact (div_le_one (Real.rpow_pos_of_pos hM₀ _)).mpr hc


end KS.Stability
