import KS.Stability.Estimates.ConservativeRegularizedPDE

open MeasureTheory Set SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Identify the conservative spatial generator at every elapsed time,
including its left trace at positive physical time. -/
theorem conservative_slice (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (z : Trajectory T) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (x v : ℝ) :
    let τ := projIcc 0 T.val T.property
    let ψ := centeredLinearizedHeightKernel ρ x
    let u := shiftedKSHeightSlope φ hφ s T
    let F := conservative_convolution
      (fun y => (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ v).val) y : ℂ)*z (τ v) y) ρ
    let Y := conservative_convolution (z (τ v)) ρ
    (schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T z v) +
      schwartzTestL1 (SchwartzMap.derivCLM ℂ ℂ ψ) (heightSourceExtend T (linearizedHeightSource T u z) v)).re =
      -iteratedDeriv 4 Y x-iteratedDeriv 2 Y x-deriv F x := by
  intro τ ψ u F Y
  let q := linearizedHeightSource T u z
  have he : (heightSourceExtend T q v : ℝ → ℂ) =ᵐ[volume]
      (fun y => (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ v).val) y : ℂ)*z (τ v) y) := by
    rw [show heightSourceExtend T q v = productL1 (u (τ v)) (z (τ v))+productL1 (z (τ v)) (u (τ v))
      from heightSourceExtend_linearizedHeightSource T u z v]
    exact linearizedHeight_physical_source_ae φ hφ s T (τ v) (add_pos_of_pos_of_nonneg hs (zero_le : 0 ≤ timeNNReal (τ v))) _
  have eqF : conservative_convolution (heightSourceExtend T q v) ρ = F := by
    funext p
    apply congrArg Complex.re
    exact integral_congr_ae (he.mono fun y hy => congrArg (· * ρ (p-y)) hy)
  rw [Complex.add_re,L2_conservative_linear _ _ hc,L1_conservative_flux _ _ hc,eqF]
  rfl

end KS.Stability