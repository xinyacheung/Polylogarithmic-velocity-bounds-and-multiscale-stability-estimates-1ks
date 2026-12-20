import KS.Stability.Estimates.ReferenceCellResidualBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set MeasureTheory

namespace KS.Stability

/-- The good/bad background cells share this parameter-error rate.
At the actual physical scales it pays both the second-derivative
coefficient error and the fourth-order potential error with the
same exponent of M and with arbitrarily chosen dissipation η. -/
theorem reference_cell_residual_physical_rate
    (P e₂ e₀ : ℝ → ℝ) {l u : ℝ} (hlu : l ≤ u)
    (hP : Differentiable ℝ P) (hPac : AbsolutelyContinuousOnInterval P l u)
    (hDac : AbsolutelyContinuousOnInterval (deriv P) l u)
    (hl : P l = 0) (hu : P u = 0)
    (hP₂ : IntervalIntegrable (fun x => (P x)^2) volume l u)
    (hD₂ : IntervalIntegrable (fun x => (deriv P x)^2) volume l u)
    (hQ₂ : IntervalIntegrable (fun x => (deriv (deriv P) x)^2) volume l u)
    (hMix : IntervalIntegrable (fun x => P x*deriv (deriv P) x) volume l u)
    (hErr : IntervalIntegrable (fun x => 2*e₂ x*(deriv P x)^2-e₀ x*(P x)^2/2) volume l u)
    (M c d C₂ C₀ η : ℝ) (hM : 1 ≤ M) (hd : 0 ≤ d)
    (hη : 0 < η) (hC₂ : 0 ≤ C₂)
    (h₂ : ∀ᵐ x : ℝ, x ∈ Ioc l u → |e₂ x| ≤ C₂*M^(2/3+2*c-d))
    (h₀ : ∀ᵐ x : ℝ, x ∈ Ioc l u → |e₀ x| ≤ C₀*M^(4/3+4*c-d)) :
    (∫ x in l..u, 2*e₂ x*(deriv P x)^2-e₀ x*(P x)^2/2) ≤
      η*(∫ x in l..u, (deriv (deriv P) x)^2)+
        (C₂^2/η+C₀/2)*M^(4/3+4*c-d)*(∫ x in l..u, (P x)^2) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have h := reference_cell_residual_budget P e₂ e₀ hlu hP hPac hDac hl hu
    hP₂ hD₂ hQ₂ hMix hErr (C₂*M^(2/3+2*c-d)) (C₀*M^(4/3+4*c-d)) η hη
    (mul_nonneg hC₂ (Real.rpow_nonneg hM0.le _)) h₂ h₀
  have hsq : (M^(2/3+2*c-d))^2 = M^(4/3+4*c-2*d) := by
    rw [← Real.rpow_natCast (M^(2/3+2*c-d)) 2, ← Real.rpow_mul hM0.le]
    congr 1
    push_cast
    ring
  have hp : (M^(2/3+2*c-d))^2 ≤ M^(4/3+4*c-d) := by
    rw [hsq]
    exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have he : (C₂*M^(2/3+2*c-d))^2/η+C₀*M^(4/3+4*c-d)/2 ≤
      (C₂^2/η+C₀/2)*M^(4/3+4*c-d) := by
    rw [mul_pow]
    calc
      _ ≤ C₂^2*M^(4/3+4*c-d)/η+C₀*M^(4/3+4*c-d)/2 :=
        add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) hη.le) le_rfl
      _ = _ := by ring
  have hm : 0 ≤ ∫ x in l..u, (P x)^2 :=
    intervalIntegral.integral_nonneg hlu fun x _ => sq_nonneg _
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hm))


end KS.Stability
