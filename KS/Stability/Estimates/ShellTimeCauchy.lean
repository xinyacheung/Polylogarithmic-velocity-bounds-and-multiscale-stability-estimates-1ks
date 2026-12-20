import KS.Stability.Estimates.ShellIntegral
open Set Filter MeasureTheory
open scoped ENNReal
namespace KS.Stability
theorem shell_time_cauchy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S X Y : Ω → ℝ) (K : ℝ) (hK : 0≤K) (hS : Integrable S μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hx : ∀ᵐ r ∂μ,0≤X r) (hy : ∀ᵐ r ∂μ,0≤Y r)
    (h : ∀ᵐ r ∂μ, |S r|≤K*(X r*Y r)) :
    |∫ r,S r ∂μ|≤K*Real.sqrt (∫ r,(X r)^2 ∂μ)*Real.sqrt (∫ r,(Y r)^2 ∂μ) := by
  have hi := memLp_one_iff_integrable.mp (hX.fun_mul (r := 1) hY)
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two hx hy
    (by simpa using hX) (by simpa using hY)
  have hxy : (∫ r,X r*Y r ∂μ)≤Real.sqrt (∫ r,(X r)^2 ∂μ)*Real.sqrt (∫ r,(Y r)^2 ∂μ) := by
    simpa [Real.sqrt_eq_rpow] using hc
  apply (abs_integral_le_integral_abs (μ := μ) (f := S)).trans
  apply (integral_mono_ae hS.abs (hi.const_mul K) h).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hxy hK).trans_eq (by ring)
end KS.Stability