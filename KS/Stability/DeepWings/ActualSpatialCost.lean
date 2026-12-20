import KS.Stability.DeepWings.ActualLinearFlux
open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- The actual linear forcing on a wing uses only the speed bound.
Derivative hats on the true background are used for regularity, and
their magnitudes do not enter the price. -/
theorem actual_deep_wing_linear_flux_abs_le (φ : H1)
    (realφ : star (h1ToL2 φ)=h1ToL2 φ) {t c d M : ℝ} (tp : 0<t) (cd : c≤d)
    (_Mp : 0≤M) (ζ : ℝ → ℝ) (Z : ContDiff ℝ 3 ζ)
    (ends : ∀ x∈({c,d} : Set ℝ),ζ x=0 ∧ deriv ζ x=0 ∧ deriv (deriv ζ) x=0)
    (cap : ∀ x∈Icc c d,|physicalKSHeightSlope φ realφ t x|≤M) :
    |∫ x in c..d,ζ x*physicalKSHeightLinearTerm φ realφ t x|≤
      M*(∫ x in c..d,|deriv ζ x|+|deriv (deriv (deriv ζ)) x|) := by
  let U := physicalKSHeightSlope φ realφ t
  let Z₁ := deriv ζ
  let Z₃ := deriv (deriv Z₁)
  have hc : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ realφ tp).continuous
  have hc₁ : Continuous Z₁ := (show ContDiff ℝ 2 Z₁ from Z.deriv').continuous
  have hc₃ : Continuous Z₃ := (show ContDiff ℝ 0 Z₃ from Z.deriv'.deriv'.deriv').continuous
  rw [actual_deep_wing_linear_flux φ realφ tp cd ζ Z ends]
  refine (intervalIntegral.abs_integral_le_integral_abs cd).trans ?_
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (μ:=volume) cd
    (((hc₁.add hc₃).mul hc).abs.intervalIntegrable c d)
    ((continuous_const.mul (hc₁.abs.add hc₃.abs)).intervalIntegrable c d)
  intro x hx
  change |(Z₁ x+Z₃ x)*U x|≤M*(|Z₁ x|+|Z₃ x|)
  rw [abs_mul,mul_comm M]
  exact mul_le_mul (abs_add_le ..) (cap x hx) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

end KS.Stability
