import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedH1
import Mathlib.Analysis.Calculus.Deriv.Support

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Convolution

namespace KS.Stability

/-- Differentiation falls on the compactly supported convolution kernel. -/
theorem iteratedDeriv_compact_convolution_right (f g : ℝ → ℂ)
    (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (n : ℕ) :
    iteratedDeriv n (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) =
      f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] iteratedDeriv n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) =
        f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] deriv g :=
      funext fun x => (HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
        hf hc (hg.of_le (by simp)) x).deriv
    rw [hd]
    exact ih (deriv g) hg.deriv' hc.deriv

theorem iteratedDeriv_real_part (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    iteratedDeriv n (fun x => (f x).re) = fun x => (iteratedDeriv n f x).re := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun x => (f x).re) = fun x => (deriv f x).re := by
      funext x
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (hf.differentiable (by simp) x).hasDerivAt).deriv
    rw [hd]
    exact ih (deriv f) hf.deriv'

/-- The linear KS test on a centered convolution kernel gives the same
linear KS expression in the physical output coordinate. -/
theorem schwartzLinear_centeredLinearizedHeightKernel_apply (ρ : Schwartz) (x y : ℝ) :
    schwartzLinear 0 (centeredLinearizedHeightKernel ρ x) y =
      -(iteratedDeriv 4 (ρ : ℝ → ℂ) (x-y)) - iteratedDeriv 2 (ρ : ℝ → ℂ) (x-y) := by
  rw [schwartzLinear_apply]
  have h : (centeredLinearizedHeightKernel ρ x : ℝ → ℂ) = fun y => ρ (x-y) :=
    funext (centeredLinearizedHeightKernel_apply ρ x)
  rw [h, iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_sub]
  norm_num
  abel

theorem schwartzTestL2_centered_linear_eq_regularized_generator
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hρ : HasCompactSupport (ρ : ℝ → ℂ)) (t : TimeInterval T) (x : ℝ) :
    let V := fun y => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ) ((s : ℝ) + t) y
    (schwartzTestL2 (schwartzLinear 0 (centeredLinearizedHeightKernel ρ x)) (h1ToL2 (P t))).re =
      -iteratedDeriv 4 V x - iteratedDeriv 2 V x := by
  dsimp only
  rw [hP.regularizedValue_eq_convolution φ₀ hφ s T P₀ P ρ t]
  let f : ℝ → ℂ := h1Representative (P t)
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hf : LocallyIntegrable f volume := (h1Representative (P t)).continuous.locallyIntegrable
  have hc : ContDiff ℝ (⊤ : ℕ∞) (f ⋆[L, volume] (ρ : ℝ → ℂ)) :=
    hρ.contDiff_convolution_right L hf (ρ.smooth ⊤)
  rw [iteratedDeriv_real_part _ hc, iteratedDeriv_real_part _ hc,
    iteratedDeriv_compact_convolution_right _ _ hf (ρ.smooth ⊤) hρ,
    iteratedDeriv_compact_convolution_right _ _ hf (ρ.smooth ⊤) hρ]
  let g₂ := fun y : ℝ => f y * iteratedDeriv 2 (ρ : ℝ → ℂ) (x-y)
  let g₄ := fun y : ℝ => f y * iteratedDeriv 4 (ρ : ℝ → ℂ) (x-y)
  have hi (n : ℕ) : Integrable (fun y : ℝ => f y * iteratedDeriv n (ρ : ℝ → ℂ) (x-y)) volume := by
    have hK : (centeredLinearizedHeightKernel (schwartzDerivative n ρ) x : ℝ → ℂ) =
        fun y => iteratedDeriv n (ρ : ℝ → ℂ) (x-y) := by
      funext y
      rw [centeredLinearizedHeightKernel_apply, schwartzDerivative_coe]
    have hm := integrable_schwartz_mul_L2 (centeredLinearizedHeightKernel (schwartzDerivative n ρ) x)
      (h1ToL2 (P t))
    apply hm.congr
    filter_upwards [h1Representative_ae (P t)] with y hy
    rw [← hy, congrFun hK y, mul_comm]
  rw [schwartzTestL2_apply]
  have he : (∫ y : ℝ, schwartzLinear 0 (centeredLinearizedHeightKernel ρ x) y * (h1ToL2 (P t)) y) =
      ∫ y, -(g₄ y) - g₂ y := by
    apply integral_congr_ae
    filter_upwards [h1Representative_ae (P t)] with y hy
    rw [schwartzLinear_centeredLinearizedHeightKernel_apply, ← hy]
    change (-iteratedDeriv 4 (ρ : ℝ → ℂ) (x-y) - iteratedDeriv 2 (ρ : ℝ → ℂ) (x-y)) * f y =
      -(g₄ y) - g₂ y
    simp only [g₂, g₄]
    ring
  have hg₄ : Integrable g₄ volume := hi 4
  have hg₂ : Integrable g₂ volume := hi 2
  have hsplit : (∫ y : ℝ, -(g₄ y) - g₂ y) =
      (∫ y : ℝ, -(g₄ y)) - ∫ y : ℝ, g₂ y := integral_sub hg₄.neg hg₂
  rw [he, hsplit, integral_neg, Complex.sub_re, Complex.neg_re]
  rfl


end KS.Stability
