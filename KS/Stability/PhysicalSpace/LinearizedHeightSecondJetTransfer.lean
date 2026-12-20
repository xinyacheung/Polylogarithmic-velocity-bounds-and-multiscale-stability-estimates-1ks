import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedWindowL2
import KS.Foundations.H1Representatives

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal Convolution

namespace KS.Stability

/-- Move a derivative through the centered test onto the actual weak
derivative. This does not differentiate the physical test representative
or introduce a negative power of the kernel scale. -/
theorem derivative_centered_weak_H1 (Q : H1) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (x : ℝ) :
    deriv (fun y => (schwartzTestL2 (centeredLinearizedHeightKernel ρ y) (h1ToL2 Q)).re) x =
      (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (h1D1 Q)).re := by
  let f : ℝ → ℂ := h1Representative Q
  let L := ContinuousLinearMap.mul ℝ ℂ
  have he : (fun y => (schwartzTestL2 (centeredLinearizedHeightKernel ρ y) (h1ToL2 Q)).re) =
      fun y => ((f ⋆[L, volume] (ρ : ℝ → ℂ)) y).re := by
    funext y
    rw [schwartzTestL2_apply]
    apply congrArg Complex.re
    change (∫ z, centeredLinearizedHeightKernel ρ y z * (h1ToL2 Q) z) =
      ∫ z, f z * ρ (y-z)
    apply integral_congr_ae
    filter_upwards [h1Representative_ae Q] with z hz
    rw [centeredLinearizedHeightKernel_apply, ← hz, mul_comm]
  rw [he]
  have hfl : LocallyIntegrable f volume := (h1Representative Q).continuous.locallyIntegrable
  have hd := HasCompactSupport.hasDerivAt_convolution_right L hfl hcρ (ρ.smooth 1) x
  have hRe : deriv (fun y => ((f ⋆[L, volume] (ρ : ℝ → ℂ)) y).re) x =
      ((f ⋆[L, volume] deriv (ρ : ℝ → ℂ)) x).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv
  rw [hRe]
  let ψ := centeredLinearizedHeightKernel ρ x
  have hw := congrArg (fun D : 𝓢'(ℝ, ℂ) => D ψ) (h1D1_toDistribution Q)
  change schwartzTestL2 ψ (h1D1 Q) =
    (∂_{(1 : ℝ)} (h1ToL2 Q : 𝓢'(ℝ, ℂ))) ψ at hw
  rw [distribution_lineDerivOne_apply] at hw
  change schwartzTestL2 ψ (h1D1 Q) =
    -schwartzTestL2 (SchwartzMap.derivCLM ℂ ℂ ψ) (h1ToL2 Q) at hw
  change ((f ⋆[L, volume] deriv (ρ : ℝ → ℂ)) x).re = (schwartzTestL2 ψ (h1D1 Q)).re
  rw [hw, schwartzTestL2_apply]
  have hh (y : ℝ) : (SchwartzMap.derivCLM ℂ ℂ ψ) y = -deriv (ρ : ℝ → ℂ) (x-y) := by
    have hc : (ψ : ℝ → ℂ) = fun v => ρ (x-v) :=
      funext (centeredLinearizedHeightKernel_apply ρ x)
    rw [SchwartzMap.derivCLM_apply, hc, ← iteratedDeriv_one, iteratedDeriv_comp_const_sub]
    simp only [pow_one, neg_smul, one_smul, iteratedDeriv_one]
  have hI : (∫ y : ℝ, (SchwartzMap.derivCLM ℂ ℂ ψ) y * (h1ToL2 Q) y) =
      -(∫ y : ℝ, f y * deriv (ρ : ℝ → ℂ) (x-y)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [h1Representative_ae Q] with y hy
    rw [hh, ← hy]
    exact (neg_mul _ _).trans (congrArg Neg.neg (mul_comm _ _))
  rw [hI, neg_neg]
  rfl

/-- At the actual H² slope lift, the second regularized jet is the
regularization of the true second weak derivative. -/
theorem IsPhysicalLinearizedHeight.second_regularized_jet_eq_test
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (t : TimeInterval T)
    (Z : H2) (hZ : h2ToL2 Z = h1D1 (P t)) (x : ℝ) :
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ) ((s : ℝ)+t)
    iteratedDeriv 2 V x = (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (h2D1 Z)).re := by
  dsimp only
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ) ((s : ℝ)+t)
  let Q := h1GraphLift (h2ToL2 Z, h2D1 Z)
  have hQ : h1ToL2 Q = h2ToL2 Z :=
    h1ToL2_h1GraphLift (h2ToL2 Z) (h2D1 Z) (h2D1_toDistribution Z).symm
  have hQD : h1D1 Q = h2D1 Z :=
    h1D1_h1GraphLift (h2ToL2 Z) (h2D1 Z) (h2D1_toDistribution Z).symm
  have he : deriv V = fun y =>
      (schwartzTestL2 (centeredLinearizedHeightKernel ρ y) (h1ToL2 Q)).re := by
    funext y
    rw [hQ,hZ]
    exact deriv_regularizedHeight_eq_test_slope φ₀ hφ s T P₀ P hP ρ hcρ t y
  change iteratedDeriv 2 V x = _
  rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, he,
    derivative_centered_weak_H1 Q ρ hcρ, hQD]


end KS.Stability
