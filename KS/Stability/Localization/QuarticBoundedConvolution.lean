import KS.Stability.Localization.QuarticKernelL1
import KS.Mathlib.FourierConvolution

open MeasureTheory Set Filter
open scoped FourierTransform

namespace KS.Stability

/-- The non-shell convolution rate only uses the bounded cutoff input.
For the original nonlinear term the first and second age singularities
are integrable, while the separated shell uses its different bound. -/
theorem localQuartic_bounded_convolution (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ (f : ℝ → ℂ) (A : ℝ), 0 ≤ A → AEStronglyMeasurable f volume →
        (∀ᵐ y ∂volume, ‖f y‖ ≤ A) → ∀ x : ℝ,
      let K := 𝓕⁻ (localQuarticMultiplier j ε τ)
      Integrable (fun y => K (x-y)*f y) ∧
        ‖∫ y,K (x-y)*f y‖ ≤ C*A*τ^(-(j : ℝ)/4) := by
  obtain ⟨C,hC,H⟩ := localQuartic_kernel_integrable j
  refine ⟨C,hC,?_⟩
  intro ε hε τ hτ f A hA hf hAf x
  dsimp only
  let K := 𝓕⁻ (localQuarticMultiplier j ε τ)
  obtain ⟨hK,hKI⟩ := H ε hε τ hτ
  have hp := volume.measurePreserving_sub_left x
  have he : MeasurableEmbedding (fun y : ℝ => x-y) := by
    exact (Homeomorph.neg ℝ |>.trans (Homeomorph.addLeft x)).measurableEmbedding
  have hKx : Integrable (fun y => K (x-y)) := hp.integrable_comp_of_integrable hK
  have hpB : ∀ᵐ y ∂volume, ‖K (x-y)*f y‖ ≤ A*‖K (x-y)‖ := by
    filter_upwards [hAf] with y hy
    rw [norm_mul,mul_comm A]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have hi := (hKx.norm.const_mul A).mono' (hKx.aestronglyMeasurable.mul hf) hpB
  refine ⟨hi,(norm_integral_le_integral_norm _).trans ?_⟩
  calc
    _ ≤ ∫ y,A*‖K (x-y)‖ := integral_mono_ae hi.norm (hKx.norm.const_mul _) hpB
    _ = A*(∫ y,‖K y‖) := by
      rw [integral_const_mul]
      exact congrArg (A*·) (hp.integral_comp he (fun y => ‖K y‖))
    _ ≤ A*(C*τ^(-(j : ℝ)/4)) := mul_le_mul_of_nonneg_left hKI hA
    _ = _ := by ring


end KS.Stability
