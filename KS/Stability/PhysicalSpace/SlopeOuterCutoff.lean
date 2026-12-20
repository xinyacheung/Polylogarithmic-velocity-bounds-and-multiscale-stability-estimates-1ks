import KS.Stability.PhysicalSpace.ActualCutSlope
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffErrorPairing

open Set MeasureTheory
namespace KS.Stability

/-- Both spatial cutoff terms in the conservative signed energy vanish
at the same inverse-radius rate, before the smoothing radius changes. -/
theorem slope_outer_cutoff_cap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R x : ℝ) (V F w : ℝ → ℝ), 1 ≤ R → |w x| ≤ 1 →
      let χ := physicalLinearizedHeightCutoff R
      let S := linearizedHeightCutoffSource χ V 0
      |w x*(χ x*V x)*S x + w x*(χ x*V x)*deriv χ x*F x| ≤
        (B/R)*((V x)^2+(deriv V x)^2+(iteratedDeriv 2 V x)^2+(iteratedDeriv 3 V x)^2+(F x)^2) := by
  obtain ⟨A,hA,h₁⟩ := linearizedHeightCutoffSource_weight_pairing_cap
  obtain ⟨D,hD,h₂⟩ := physicalLinearizedHeightCutoff_derivative_cap
  refine ⟨18*A+D,by positivity,?_⟩
  intro R x V F w hR hw χ S
  have hp : 0 < R := zero_lt_one.trans_le hR
  let J := (V x)^2+(deriv V x)^2+(iteratedDeriv 2 V x)^2+(iteratedDeriv 3 V x)^2
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hlin : |χ x*V x*S x| ≤ (18*A/R)*J := by
    have H := h₁ R x 0 V 0 0 0 hR le_rfl (by simp) (by simp)
    simpa [S,χ,J,mul_comm A (18:ℝ)] using H
  have hχ := physicalLinearizedHeightCutoff_geometry hp x
  have hweight : |w x*χ x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hχ.1]
    exact (mul_le_mul hw hχ.2.1 hχ.1 zero_le_one).trans_eq (one_mul 1)
  have hc : |deriv χ x| ≤ D/R := by simpa only [χ,iteratedDeriv_one] using h₂ R x 1 hR le_rfl (by decide)
  have hVF : |V x*F x| ≤ J+(F x)^2 := by
    rw [abs_mul]
    have h := sq_nonneg (|V x|-|F x|)
    rw [sub_sq,sq_abs,sq_abs] at h
    dsimp only [J]
    nlinarith only [h,sq_nonneg (deriv V x),sq_nonneg (iteratedDeriv 2 V x),sq_nonneg (iteratedDeriv 3 V x),sq_nonneg (V x),sq_nonneg (F x)]
  have he (a b : ℝ) (ha : |a| ≤ 1) : |a*b| ≤ |b| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg b)
  have hL : |w x*(χ x*V x)*S x| ≤ (18*A/R)*J := by
    rw [mul_assoc]; exact (he _ _ hw).trans hlin
  have hF : |w x*(χ x*V x)*deriv χ x*F x| ≤ (D/R)*(J+(F x)^2) := by
    rw [show w x*(χ x*V x)*deriv χ x*F x = (w x*χ x)*(deriv χ x*(V x*F x)) by ring]
    refine (he _ _ hweight).trans ?_
    rw [abs_mul]; exact mul_le_mul hc hVF (abs_nonneg _) (div_nonneg hD hp.le)
  refine (abs_add_le ..).trans ((add_le_add hL hF).trans ?_)
  change 18*A/R*J+D/R*(J+(F x)^2) ≤ (18*A+D)/R*(J+(F x)^2)
  rw [add_div,add_mul]
  have hsmall : J ≤ J+(F x)^2 := le_add_of_nonneg_right (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 18*A/R by positivity)) le_rfl

end KS.Stability
