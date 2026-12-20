import KS.Stability.Estimates.ShellTimeCauchy
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory Filter
namespace KS.Stability
/-- The actual off-diagonal kernel pairing costs its Hilbert--Schmidt norm
times the two actual vector norms. The first vector will be the primitive
of the complementary curvature. -/
theorem shock_ritz_cross_hilbert_schmidt (μ : Measure ℝ) [SFinite μ]
    (K : ℝ×ℝ→ℝ) (G P : ℝ→ℝ) (km : MemLp K 2 (μ.prod μ))
    (gm : MemLp G 2 μ) (pm : MemLp P 2 μ) :
    |∫ z:ℝ×ℝ,K z*(G z.1*P z.2) ∂μ.prod μ|≤
      Real.sqrt (∫ z:ℝ×ℝ,(K z)^2 ∂μ.prod μ)*Real.sqrt (∫ s,(G s)^2 ∂μ)*Real.sqrt (∫ s,(P s)^2 ∂μ) := by
  let Z:=fun z : ℝ×ℝ=>G z.1*P z.2
  have sm : AEStronglyMeasurable Z (μ.prod μ):=gm.aestronglyMeasurable.comp_fst.mul pm.aestronglyMeasurable.comp_snd
  have zi : MemLp Z 2 (μ.prod μ):=by
    apply (memLp_two_iff_integrable_sq sm).mpr
    simpa only [Z,mul_pow] using gm.integrable_sq.mul_prod pm.integrable_sq
  have cs:=shell_time_cauchy (μ.prod μ) (fun z=>K z*Z z) (fun z=>|K z|) (fun z=>|Z z|) 1 zero_le_one
    (memLp_one_iff_integrable.mp (km.fun_mul (r:=1) zi)) km.norm zi.norm
    (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>abs_nonneg _)
    (Eventually.of_forall fun _=>by simp [abs_mul])
  simp only [one_mul,sq_abs,Z,mul_pow] at cs
  rw [integral_prod_mul (fun s=>(G s)^2) (fun s=>(P s)^2),
      Real.sqrt_mul (integral_nonneg (fun _=>sq_nonneg _)),←mul_assoc] at cs
  exact cs
end KS.Stability