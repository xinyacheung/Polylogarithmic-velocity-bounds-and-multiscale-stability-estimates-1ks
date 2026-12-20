import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionPDE
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffSource

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- The actual drift error in the input-point variable. -/
noncomputable def centeredLinearizedHeightDriftError (ρ : Schwartz) (U z : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, (ρ (x-y)).re * ((U x - U y) * z y)

theorem real_centeredHeightSlope_eq_integral (ρ : Schwartz) (x : ℝ) (z : L2)
    (hρ : ∀ y, (ρ y).im = 0) :
    Integrable (fun y => (ρ (x-y)).re * (z y).re) volume ∧
    (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) z).re =
      ∫ y, (ρ (x-y)).re * (z y).re := by
  let ψ := centeredLinearizedHeightKernel ρ x
  have hi := integrable_schwartz_mul_L2 ψ z
  have hf (y : ℝ) : (ψ y * z y).re = (ρ (x-y)).re * (z y).re := by
    change (centeredLinearizedHeightKernel ρ x y * z y).re = _
    rw [centeredLinearizedHeightKernel_apply, Complex.mul_re, hρ, zero_mul, sub_zero]
  refine ⟨(Complex.reCLM.integrable_comp hi).congr (Eventually.of_forall hf), ?_⟩
  rw [schwartzTestL2_apply]
  refine (integral_re hi).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall hf)

theorem real_centeredHeightDrift_integrable
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (hs : 0 < s) (P : C(TimeInterval T, H1)) (ρ : Schwartz)
    (hρ : ∀ y, (ρ y).im = 0) (t : TimeInterval T) (x : ℝ) :
    Integrable (fun y => (ρ (x-y)).re *
      (physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (t : ℝ)) y * ((h1D1 (P t)) y).re)) volume := by
  let u := shiftedKSHeightSlope φ₀ hφ s T t
  let z := h1D1 (P t)
  let ψ := centeredLinearizedHeightKernel ρ x
  let g := productL1 u z + productL1 z u
  have hi := integrable_schwartz_mul_L1 ψ g
  apply (Complex.reCLM.integrable_comp hi).congr
  have hpos : 0 < s + timeNNReal t := lt_of_lt_of_le hs (le_add_of_nonneg_right zero_le)
  filter_upwards [linearizedHeight_physical_source_ae φ₀ hφ s T t hpos z] with y hy
  change (ψ y * g y).re = _
  rw [hy, centeredLinearizedHeightKernel_apply]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hρ,
    NNReal.coe_add]
  rfl

/-- The weak right-hand side is L V − U V_x plus the actual drift
commutator for this kernel and this primitive. -/
theorem IsPhysicalLinearizedHeight.regularized_RHS_with_drift_error
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (t : TimeInterval T) (x : ℝ) :
    let τ := (s : ℝ) + (t : ℝ)
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) τ
    let U := physicalKSHeightSlope φ₀ hφ τ
    let z := fun y => ((h1D1 (P t)) y).re
    (linearizedHeightWeakRHS φ₀ hφ s T P (centeredLinearizedHeightKernel ρ x) t).re =
      -iteratedDeriv 4 V x - iteratedDeriv 2 V x - U x * deriv V x +
        centeredLinearizedHeightDriftError ρ U z x := by
  dsimp only
  let τ := (s : ℝ) + (t : ℝ)
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) τ
  let U := physicalKSHeightSlope φ₀ hφ τ
  let z := fun y => ((h1D1 (P t)) y).re
  let f := fun y => (ρ (x-y)).re * z y
  let g := fun y => (ρ (x-y)).re * (U y * z y)
  have hf : Integrable f volume := (real_centeredHeightSlope_eq_integral ρ x (h1D1 (P t)) hρ).1
  have hg : Integrable g volume := real_centeredHeightDrift_integrable φ₀ hφ s T hs P ρ hρ t x
  have hv : deriv V x = ∫ y, f y :=
    (deriv_regularizedHeight_eq_test_slope φ₀ hφ s T P₀ P hP ρ hc t x).trans
      (real_centeredHeightSlope_eq_integral ρ x (h1D1 (P t)) hρ).2
  have hError : centeredLinearizedHeightDriftError ρ U z x =
      U x * deriv V x - ∫ y, g y := by
    unfold centeredLinearizedHeightDriftError
    have he : (∫ y, (ρ (x-y)).re * ((U x - U y) * z y)) =
        ∫ y, U x * f y - g y := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [f, g]; ring
    have hsplit : (∫ y, U x * f y - g y) = (∫ y, U x * f y) - ∫ y, g y :=
      integral_sub (hf.const_mul (U x)) hg
    rw [he, hsplit, integral_const_mul, hv]
  let ψ := centeredLinearizedHeightKernel ρ x
  have htime := hasDerivAt_linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ) τ x
  have hp := hP.regularized_convolution_equation φ₀ hφ s T hs P₀ P ρ hc hρ t x
  have heq : (linearizedHeightWeakRHS φ₀ hφ s T P ψ (τ - s)).re =
      -iteratedDeriv 4 V x - iteratedDeriv 2 V x - ∫ y, g y := htime.unique hp
  have hτ : τ - (s : ℝ) = t := add_sub_cancel_left _ _
  rw [hτ] at heq
  rw [heq]
  change -iteratedDeriv 4 V x - iteratedDeriv 2 V x - (∫ y, g y) =
    -iteratedDeriv 4 V x - iteratedDeriv 2 V x - U x * deriv V x +
      centeredLinearizedHeightDriftError ρ U z x
  rw [hError]
  ring

/-- Multiplication by the spatial cutoff keeps the drift commutator and all
cutoff terms in the actual equation. -/
theorem IsPhysicalLinearizedHeight.regularized_cutoff_RHS
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) (t : TimeInterval T) (x : ℝ) :
    let τ := (s : ℝ) + (t : ℝ)
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) τ
    let U := physicalKSHeightSlope φ₀ hφ τ
    let z := fun y => ((h1D1 (P t)) y).re
    let W := fun x => χ x * V x
    χ x * (linearizedHeightWeakRHS φ₀ hφ s T P (centeredLinearizedHeightKernel ρ x) t).re =
      -iteratedDeriv 4 W x - iteratedDeriv 2 W x - U x * deriv W x +
        (χ x * centeredLinearizedHeightDriftError ρ U z x + linearizedHeightCutoffSource χ V U x) := by
  dsimp only
  let τ := (s : ℝ) + (t : ℝ)
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) τ
  let U := physicalKSHeightSlope φ₀ hφ τ
  let z := fun y => ((h1D1 (P t)) y).re
  have hV : ContDiff ℝ 4 V := hP.regularizedValue_contDiff_four φ₀ hφ s T P₀ P ρ hc t
  have he := hP.regularized_RHS_with_drift_error φ₀ hφ s T hs P₀ P ρ hc hρ t x
  have hcut := linearizedHeightCutoffSource_eq χ V U hχ hV x
  dsimp only at hcut he
  rw [he, mul_add]
  rw [hcut]
  ring


end KS.Stability
