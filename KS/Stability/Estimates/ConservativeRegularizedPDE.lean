import KS.Stability.Estimates.ConservativeConvolution

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- The conservative PDE integrated in elapsed time, for the genuine L²
solution and the actual physical product U z. Spatial differentiation of
the flux has its sign from the reflected test kernel. -/
theorem conservative_regularized_PDE (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (f : realL2Space) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (x : ℝ) (t : TimeInterval T) :
    let z := slopeU φ hφ s T f
    let τ := projIcc 0 T.val T.property
    let Y := fun v => conservative_convolution (z (τ v)) ρ
    let F := fun v => conservative_convolution
      (fun y => (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ v).val) y : ℂ)*z (τ v) y) ρ
    Y t.val x-conservative_convolution f.val ρ x =
      ∫ v in (0:ℝ)..t.val, -iteratedDeriv 4 (Y v) x-iteratedDeriv 2 (Y v) x-deriv (F v) x := by
  intro z τ Y F
  let u := shiftedKSHeightSlope φ hφ s T
  let ψ := centeredLinearizedHeightKernel ρ x
  let q := linearizedHeightSource T u z
  let A := fun v => schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T z v)
  let B := fun v => schwartzTestL1 (SchwartzMap.derivCLM ℂ ℂ ψ) (heightSourceExtend T q v)
  have hz : z = slopeMap T u f.val z := (((conservative_operator φ hφ s T).choose_spec f).2 z).mpr rfl
  have H := congrArg Complex.re (conservative_weak T u z f.val hz ψ t)
  have hi : Continuous (fun v => A v+B v) :=
    ((schwartzTestL2 _).continuous.comp (continuous_trajectoryExtend ..)).add
    ((schwartzTestL1 _).continuous.comp (heightSourceExtend T q).continuous)
  change (schwartzTestL2 ψ (z t)-schwartzTestL2 ψ f.val).re = (∫ v in (0:ℝ)..t.val, A v+B v).re at H
  rw [Complex.sub_re,L2_conservative_test,L2_conservative_test] at H
  have he : Y t.val x = conservative_convolution (z t) ρ x := by
    change conservative_convolution (z (projIcc 0 T.val T.property t.val)) ρ x = _
    exact congrArg (fun r : TimeInterval T => conservative_convolution (z r) ρ x) (projIcc_of_mem T.property t.property)
  rw [he,H]
  apply (Complex.reCLM.intervalIntegral_comp_comm (hi.intervalIntegrable (μ := volume) 0 t.val)).symm.trans
  apply intervalIntegral.integral_congr
  intro v _
  have hflux : (heightSourceExtend T q v : ℝ → ℂ) =ᵐ[volume]
      (fun y => (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ v).val) y : ℂ)*z (τ v) y) := by
    rw [show heightSourceExtend T q v = productL1 (u (τ v)) (z (τ v))+productL1 (z (τ v)) (u (τ v))
      from heightSourceExtend_linearizedHeightSource T u z v]
    exact linearizedHeight_physical_source_ae φ hφ s T (τ v) (add_pos_of_pos_of_nonneg hs (zero_le : 0 ≤ timeNNReal (τ v))) _
  have hcF : conservative_convolution (heightSourceExtend T q v) ρ = F v := by
    funext p
    apply congrArg Complex.re
    change (∫ y, (heightSourceExtend T q v) y*ρ (p-y)) = _
    exact integral_congr_ae (hflux.mono fun y hy => congrArg (· * ρ (p-y)) hy)
  change (A v+B v).re = _
  rw [Complex.add_re]
  change (schwartzTestL2 (schwartzLinear 0 (centeredLinearizedHeightKernel ρ x)) (z (τ v))).re +
    (schwartzTestL1 (SchwartzMap.derivCLM ℂ ℂ (centeredLinearizedHeightKernel ρ x)) (heightSourceExtend T q v)).re = _
  rw [L2_conservative_linear _ _ hc,L1_conservative_flux _ _ hc,hcF]
  rfl

end KS.Stability