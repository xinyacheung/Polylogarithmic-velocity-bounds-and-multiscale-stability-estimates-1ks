import KS.Stability.DeepWings.ActualMinimizedResidualInterval
import KS.Stability.Estimates.ShellTimeCauchy

open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal ContDiff Topology
namespace KS.Stability

/-- The selected phase inherits the physical square comparison with
the centered profile. Only this minimization, and not a bound for the
phase displacement or its derivative, is needed for the parameter slot. -/
theorem actual_deep_wing_minimizer_L1_of_centered_square (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t l r W D : ℝ} (tp : 0<t)
    (lr : l≤r) (_Wp : 0≤W) (_Dp : 0≤D) (ψ S S₀ : ℝ→ℝ)
    (cp : Continuous ψ) (cs : Continuous S) (_cs₀ : Continuous S₀)
    (width : (∫ x in l..r,(ψ x)^2)≤W) :
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x=>U x-S x
    (∫ x in l..r,(ψ x)^2*(V x)^2)≤(∫ x in l..r,(ψ x)^2*(U x-S₀ x)^2) →
    (∫ x in l..r,(ψ x)^2*(U x-S₀ x)^2)≤D →
    (∫ x in l..r,(ψ x)^2*|V x|)≤Real.sqrt W*Real.sqrt D := by
  intro U V min source
  let μ := volume.restrict (Ioc l r)
  let f := fun x => |ψ x|
  let g := fun x => |ψ x*V x|
  have vv : Continuous V := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous.sub cs
  have fc : Continuous f := cp.abs
  have gc : Continuous g := (cp.mul vv).abs
  have fLp : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq fc.aestronglyMeasurable).2
      ((fc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have gLp : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq gc.aestronglyMeasurable).2
      ((gc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have Hölder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (f:=f) (g:=g) (Eventually.of_forall (fun _=>abs_nonneg _))
    (Eventually.of_forall (fun _=>abs_nonneg _)) (by simpa using fLp) (by simpa using gLp)
  have H : (∫ x,(ψ x)^2*|V x| ∂μ)≤
      Real.sqrt (∫ x,(ψ x)^2 ∂μ)*Real.sqrt (∫ x,(ψ x)^2*(V x)^2 ∂μ) := by
    simpa only [f,g,Real.sqrt_eq_rpow,Real.rpow_two,abs_mul,←mul_assoc,←pow_two,sq_abs,mul_pow,abs_of_nonneg (abs_nonneg _)]
      using Hölder
  simp only [μ,←intervalIntegral.integral_of_le lr] at H
  exact H.trans (mul_le_mul (Real.sqrt_le_sqrt width) (Real.sqrt_le_sqrt (min.trans source))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end KS.Stability
