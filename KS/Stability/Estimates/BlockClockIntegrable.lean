import KS.Stability.Estimates.IntegrableClockSeries
import KS.Stability.Estimates.AccumulatedRateGronwall

open MeasureTheory Set Filter
open scoped BigOperators
namespace KS.Stability

/-- Charge the clock of each receiving block to its own peak mass. The
hypotheses bound the supremum of integrals, not the integral of the supremum. -/
theorem block_clock_integrable {ι τ : Type*} [Countable ι] [MeasurableSpace τ]
    (μ : Measure τ) (b y : ι → τ → ℝ) (M : ι → ℝ) (g : ℝ)
    (hb : ∀ i, Integrable (b i) μ) (hb₀ : ∀ i, 0 ≤ᵐ[μ] b i)
    (hg : ∀ i, (∫ t, b i t ∂μ) ≤ g) (hy : ∀ i, AEStronglyMeasurable (y i) μ)
    (hyM : ∀ i, ∀ᵐ t ∂μ, (y i t)^2 ≤ M i) (hM : ∀ i, 0 ≤ M i)
    (hMs : Summable M) :
    Integrable (fun t => ∑' i, b i t*(y i t)^2) μ := by
  let f := fun i t => b i t*(y i t)^2
  have H (i : ι) : ∀ᵐ t ∂μ, ‖f i t‖ ≤ b i t*M i := by
    filter_upwards [hb₀ i,hyM i] with t h₀ h₁
    rw [Real.norm_of_nonneg (mul_nonneg h₀ (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left h₁ h₀
  have hi (i : ι) : Integrable (f i) μ := ((hb i).mul_const (M i)).mono'
    ((hb i).aestronglyMeasurable.mul ((hy i).pow 2)) (H i)
  have hc (i : ι) : (∫ t, ‖f i t‖ ∂μ) ≤ g*M i := by
    have H' := integral_mono_ae (hi i).norm ((hb i).mul_const (M i)) (H i)
    rw [integral_mul_const] at H'
    exact H'.trans (mul_le_mul_of_nonneg_right (hg i) (hM i))
  have hs : Summable (fun i => ∫ t, ‖f i t‖ ∂μ) :=
    (hMs.mul_left g).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hc
  exact integrable_clock_series μ f hi hs

end KS.Stability
