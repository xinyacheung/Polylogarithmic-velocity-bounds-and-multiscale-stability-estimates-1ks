import KS.Stability.PhysicalSpace.SlopeOuterSlice

open Set MeasureTheory
namespace KS.Stability

/-- Uniform in the spatial cutoff, the commutator is paired with at most
one spatial derivative of the same regularized solution. -/
theorem slope_test_deriv_cap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R x m o : ℝ) (V : ℝ → ℝ), 1 ≤ R → |m|=1 → Differentiable ℝ V →
      let χ := physicalLinearizedHeightCutoff R
      let w := daviesWeight m o
      let Y := χ*V
      let T := χ x*(deriv w x*Y x+w x*deriv Y x)
      T^2 ≤ B*((V x)^2+(deriv V x)^2) := by
  obtain ⟨D,hD,H⟩ := physicalLinearizedHeightCutoff_derivative_cap
  refine ⟨2*(1+D)^2+2,by positivity,?_⟩
  intro R x m o V hR hm hV χ w Y T
  have hp := zero_lt_one.trans_le hR
  have hχ := physicalLinearizedHeightCutoff_geometry hp x
  have hχ' : |χ x| ≤ 1 := (abs_of_nonneg hχ.1).trans_le hχ.2.1
  have hw := (davies_weight_caps m o).2 x
  have hw' : |w x| ≤ 1 := (abs_of_pos hw.1).trans_le hw.2.1
  have hwd : |deriv w x| ≤ 1 := by simpa [hm] using hw.2.2.1.trans (mul_le_mul_of_nonneg_left hw.2.1 (abs_nonneg m))
  have hd : |deriv χ x| ≤ D :=
    (show |deriv χ x| ≤ D/R by simpa only [χ,iteratedDeriv_one] using H R x 1 hR le_rfl (by decide)).trans (div_le_self hD hR)
  have he (a b : ℝ) (ha : |a| ≤ 1) : |a*b| ≤ |b| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg b)
  have hY : |Y x| ≤ |V x| := he _ _ hχ'
  have dy : deriv Y x = deriv χ x*V x+χ x*deriv V x :=
    (((physicalLinearizedHeightCutoff_smooth R).differentiable (by decide) x).hasDerivAt.fun_mul (hV x).hasDerivAt).deriv
  have hY' : |deriv Y x| ≤ D*|V x|+|deriv V x| := by
    rw [dy]
    refine (abs_add_le ..).trans (add_le_add ?_ (he _ _ hχ'))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have hT : |T| ≤ (1+D)*|V x|+|deriv V x| := by
    refine (he _ _ hχ').trans ((abs_add_le ..).trans ?_)
    have h := add_le_add ((he _ _ hwd).trans hY) ((he _ _ hw').trans hY')
    linarith only [h]
  have h := pow_le_pow_left₀ (abs_nonneg T) hT 2
  have hh := sq_nonneg ((1+D)*|V x|-|deriv V x|)
  rw [sq_abs T,add_sq,mul_pow (1+D),sq_abs,sq_abs] at h
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
  nlinarith only [h,hh,sq_nonneg (V x),mul_nonneg (sq_nonneg (1+D)) (sq_nonneg (deriv V x))]

end KS.Stability
