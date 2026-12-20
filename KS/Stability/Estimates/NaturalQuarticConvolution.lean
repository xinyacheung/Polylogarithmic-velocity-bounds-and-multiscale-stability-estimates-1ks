import KS.Mathlib.FourierConvolution
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory
open scoped FourierTransform Convolution

namespace KS.Stability

/-- The inverse Fourier kernel realizes the multiplier on integrable
data. Its pointwise amplitude bound uses only the input amplitude and
the true kernel L¹ mass. -/
theorem inverseFourier_bounded_convolution (g f : ℝ → ℂ)
    (hg : Continuous g) (hgi : Integrable g) (hK : Integrable (𝓕⁻ g))
    (hf : Integrable f) (A : ℝ) (_hA : 0 ≤ A) (hfa : ∀ x, ‖f x‖ ≤ A) :
    let K := 𝓕⁻ g
    let V := K ⋆[ContinuousLinearMap.mul ℂ ℂ] f
    Integrable V ∧ 𝓕 V = (fun ξ => g ξ*𝓕 f ξ) ∧
      ∀ x, ‖V x‖ ≤ A*(∫ y, ‖K y‖) := by
  dsimp only
  let K := 𝓕⁻ g
  let V := K ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  have hKi : Integrable K := hK
  refine ⟨hKi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf,?_,?_⟩
  · funext ξ
    change 𝓕 V ξ = _
    rw [show 𝓕 V ξ = 𝓕 K ξ*𝓕 f ξ from Real.fourier_mul_convolution_eq hKi hf ξ]
    have hFg : Integrable (𝓕 g) := by
      simpa only [neg_mul,one_mul,Real.fourierInv_eq_fourier_neg,neg_neg] using
        hK.comp_mul_left' (show (-1 : ℝ) ≠ 0 by norm_num)
    rw [show 𝓕 K = g from hg.fourier_fourierInv_eq hgi hFg]
  · intro x
    change ‖∫ y, K y*f (x-y)‖ ≤ A*(∫ y, ‖K y‖)
    have hDom : Integrable (fun y => A*‖K y‖) := hKi.norm.const_mul A
    have hPt (y : ℝ) : ‖K y*f (x-y)‖ ≤ A*‖K y‖ := by
      rw [norm_mul,mul_comm A]
      exact mul_le_mul_of_nonneg_left (hfa _) (norm_nonneg _)
    have hi : Integrable (fun y => K y*f (x-y)) := by
      apply hDom.mono' (hKi.aestronglyMeasurable.mul ?_) (Filter.Eventually.of_forall hPt)
      exact hf.aestronglyMeasurable.comp_measurePreserving (volume.measurePreserving_sub_left x)
    have H := integral_mono hi.norm hDom hPt
    rw [integral_const_mul] at H
    exact (norm_integral_le_integral_norm _).trans H


end KS.Stability
