import KS.Stability.PhysicalSpace.LinearizedHeightEnergyMaterialTrace
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Convolution

namespace KS.Stability

/-- The actual Schwartz test of convolution at x. Reflection gives the
argument x-y with the same convolution sign as the drift estimate. -/
noncomputable def centeredLinearizedHeightKernel (ρ : Schwartz) (x : ℝ) : Schwartz :=
  ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)) ρ).compSubConstCLM ℂ x

theorem centeredLinearizedHeightKernel_apply (ρ : Schwartz) (x y : ℝ) :
    centeredLinearizedHeightKernel ρ x y = ρ (x-y) := by
  simp [centeredLinearizedHeightKernel, neg_sub]

/-- At every actual time, the spatially tested primitive is convolution
of its true Sobolev representative with the chosen Schwartz kernel. -/
theorem IsPhysicalLinearizedHeight.regularizedValue_eq_convolution (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz) (t : TimeInterval T) :
    (fun x => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ) ((s : ℝ) + t) x) =
    fun x => ((h1Representative (P t)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (ρ : ℝ → ℂ)) x |>.re := by
  funext x
  rw [hP.regularizedValue_at φ₀ hφ s T P₀ P _ t x, schwartzTestL2_apply]
  apply congrArg Complex.re
  change (∫ y : ℝ, centeredLinearizedHeightKernel ρ x y * (h1ToL2 (P t)) y) =
    ∫ y : ℝ, h1Representative (P t) y * ρ (x-y)
  apply integral_congr_ae
  filter_upwards [h1Representative_ae (P t)] with y hy
  rw [centeredLinearizedHeightKernel_apply, hy, mul_comm]

/-- Compactly supported Schwartz kernels give the spatial C⁴ qualification
on the genuine tested primitive at each actual time. -/
theorem IsPhysicalLinearizedHeight.regularizedValue_contDiff_four (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P)
    (ρ : Schwartz) (hρ : HasCompactSupport (ρ : ℝ → ℂ)) (t : TimeInterval T) :
    ContDiff ℝ 4 (fun x => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ) ((s : ℝ) + t) x) := by
  rw [hP.regularizedValue_eq_convolution φ₀ hφ s T P₀ P ρ t]
  have hl : LocallyIntegrable (h1Representative (P t) : ℝ → ℂ) volume :=
    (h1Representative (P t)).continuous.locallyIntegrable
  exact Complex.reCLM.contDiff.comp
    (hρ.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hl (ρ.smooth 4))


end KS.Stability
