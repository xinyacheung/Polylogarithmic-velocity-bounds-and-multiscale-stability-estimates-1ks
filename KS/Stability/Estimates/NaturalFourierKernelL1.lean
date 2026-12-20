import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory
open scoped FourierTransform

namespace KS.Stability

/-- An absolutely integrable multiplier and its second frequency
derivative control the physical kernel in L¹. This is the kernel-side
estimate needed for short-time L∞ smoothing, so it avoids any
space-wide L² cost in that later step. -/
theorem inverseFourier_kernel_L1 {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g)
    (hi : ∀ j ≤ 2, Integrable (iteratedDeriv j g)) :
    Integrable (𝓕⁻ g) ∧
      (∫ x, ‖𝓕⁻ g x‖) ≤ Real.pi*
        ((∫ ξ, ‖g ξ‖)+(4*Real.pi^2)⁻¹*(∫ ξ, ‖iteratedDeriv 2 g ξ‖)) := by
  let C := (∫ ξ, ‖g ξ‖)+(4*Real.pi^2)⁻¹*(∫ ξ, ‖iteratedDeriv 2 g ξ‖)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hG : Integrable g := by simpa only [iteratedDeriv_zero] using hi 0 (by decide)
  have hf : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hG
  have hf' : Continuous (𝓕⁻ g) := by
    rw [show 𝓕⁻ g = (𝓕 g) ∘ (fun x : ℝ => -x) from funext (Real.fourierInv_eq_fourier_neg g)]
    exact hf.comp continuous_neg
  have hdom : Integrable (fun x : ℝ => C*(1+x^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  have hp (x : ℝ) : ‖𝓕⁻ g x‖ ≤ C*(1+x^2)⁻¹ := by
    rw [Real.fourierInv_eq_fourier_neg]
    have H := Real.one_add_sq_mul_norm_fourier_le hg hi (-x)
    rw [neg_sq] at H
    exact (le_div_iff₀ (show 0 < 1+x^2 by positivity)).mpr
      (by simpa only [mul_comm (1+x^2)] using H)
  have hL : Integrable (𝓕⁻ g) := hdom.mono' hf'.aestronglyMeasurable (Filter.Eventually.of_forall hp)
  refine ⟨hL,?_⟩
  have H := integral_mono hL.norm hdom hp
  rw [integral_const_mul,integral_univ_inv_one_add_sq,mul_comm C Real.pi] at H
  exact H


end KS.Stability
