import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionGenerator
import KS.Stability.PhysicalSpace.LinearizedHeightPaste

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal Convolution

namespace KS.Stability

/-- The derivative of the actual regularization is the regularization of
the same H¹ weak slope. The test derivative transfers once with a minus sign. -/
theorem deriv_regularizedHeight_eq_test_slope
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hρ : HasCompactSupport (ρ : ℝ → ℂ)) (t : TimeInterval T) (x : ℝ) :
    let V := fun y => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ) ((s : ℝ) + t) y
    deriv V x = (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (h1D1 (P t))).re := by
  dsimp only
  rw [hP.regularizedValue_eq_convolution φ₀ hφ s T P₀ P ρ t]
  let f : ℝ → ℂ := h1Representative (P t)
  let L := ContinuousLinearMap.mul ℝ ℂ
  let ψ := centeredLinearizedHeightKernel ρ x
  have hf : LocallyIntegrable f volume := (h1Representative (P t)).continuous.locallyIntegrable
  have hd := HasCompactSupport.hasDerivAt_convolution_right L hf hρ (ρ.smooth 1) x
  have hRe : deriv (fun y => (f ⋆[L, volume] (ρ : ℝ → ℂ)) y |>.re) x =
      ((f ⋆[L, volume] deriv (ρ : ℝ → ℂ)) x).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv
  change deriv (fun y => (f ⋆[L, volume] (ρ : ℝ → ℂ)) y |>.re) x = _
  rw [hRe]
  have hw := congrArg (fun D : 𝓢'(ℝ, ℂ) => D ψ) (h1D1_toDistribution (P t))
  change schwartzTestL2 ψ (h1D1 (P t)) =
    (∂_{(1 : ℝ)} (h1ToL2 (P t) : 𝓢'(ℝ, ℂ))) ψ at hw
  rw [distribution_lineDerivOne_apply] at hw
  change schwartzTestL2 ψ (h1D1 (P t)) =
    -schwartzTestL2 (SchwartzMap.derivCLM ℂ ℂ ψ) (h1ToL2 (P t)) at hw
  rw [hw, schwartzTestL2_apply]
  have hψ (y : ℝ) : (SchwartzMap.derivCLM ℂ ℂ ψ) y = -deriv (ρ : ℝ → ℂ) (x-y) := by
    have hh : (ψ : ℝ → ℂ) = fun v => ρ (x-v) :=
      funext (centeredLinearizedHeightKernel_apply ρ x)
    rw [SchwartzMap.derivCLM_apply, hh, ← iteratedDeriv_one, iteratedDeriv_comp_const_sub]
    simp only [pow_one, neg_smul, one_smul, iteratedDeriv_one]
  have he : (∫ y : ℝ, (SchwartzMap.derivCLM ℂ ℂ ψ) y * (h1ToL2 (P t)) y) =
      -(∫ y : ℝ, f y * deriv (ρ : ℝ → ℂ) (x-y)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [h1Representative_ae (P t)] with y hy
    rw [hψ, ← hy]
    exact (neg_mul _ _).trans (congrArg Neg.neg (mul_comm _ _))
  rw [he, neg_neg]
  rfl

/-- For a real spatial kernel, the drift part of the actual weak generator
is the convolution of the physical drift times the true Sobolev slope. -/
theorem real_centeredHeightDrift_eq_physical
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (hs : 0 < s) (P : C(TimeInterval T, H1)) (ρ : Schwartz)
    (hρ : ∀ y, (ρ y).im = 0) (t : TimeInterval T) (x : ℝ) :
    let u := shiftedKSHeightSlope φ₀ hφ s T t
    let z := h1D1 (P t)
    let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (t : ℝ))
    (schwartzTestL1 (centeredLinearizedHeightKernel ρ x)
      (productL1 u z + productL1 z u)).re =
       ∫ y, (ρ (x-y)).re * (U y * (z y).re) := by
  dsimp only
  let u := shiftedKSHeightSlope φ₀ hφ s T t
  let z := h1D1 (P t)
  let ψ := centeredLinearizedHeightKernel ρ x
  let g := productL1 u z + productL1 z u
  change (schwartzTestL1 ψ g).re = _
  rw [schwartzTestL1_apply]
  refine (integral_re (integrable_schwartz_mul_L1 ψ g)).symm.trans ?_
  apply integral_congr_ae
  have hpos : 0 < s + timeNNReal t := lt_of_lt_of_le hs (le_add_of_nonneg_right zero_le)
  filter_upwards [linearizedHeight_physical_source_ae φ₀ hφ s T t hpos z] with y hy
  change (ψ y * g y).re = _
  rw [hy, centeredLinearizedHeightKernel_apply]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hρ,
    NNReal.coe_add]
  rfl

/-- The actual spatially regularized primitive solves the pointwise linear
equation with the genuine convolution drift on its right-hand side. -/
theorem IsPhysicalLinearizedHeight.regularized_convolution_equation
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (t : TimeInterval T) (x : ℝ) :
    let τ := (s : ℝ) + (t : ℝ)
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    HasDerivAt (fun r => V r x)
      (-iteratedDeriv 4 (V τ) x - iteratedDeriv 2 (V τ) x -
        ∫ y, (ρ (x-y)).re * (physicalKSHeightSlope φ₀ hφ τ y * ((h1D1 (P t)) y).re)) τ := by
  dsimp only
  have hd := hasDerivAt_linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ) ((s : ℝ) + (t : ℝ)) x
  apply hd.congr_deriv
  rw [add_sub_cancel_left, linearizedHeightWeakRHS_at]
  simp only [Complex.sub_re]
  have hD := real_centeredHeightDrift_eq_physical φ₀ hφ s T hs P ρ hρ t x
  change (schwartzTestL1 (centeredLinearizedHeightKernel ρ x)
    (productL1 (h1D1 (globalHeight φ₀ hφ (s + timeNNReal t))) (h1D1 (P t)) +
     productL1 (h1D1 (P t)) (h1D1 (globalHeight φ₀ hφ (s + timeNNReal t))))).re = _ at hD
  rw [schwartzTestL2_centered_linear_eq_regularized_generator φ₀ hφ s T P₀ P hP ρ hc t x, hD]


end KS.Stability
