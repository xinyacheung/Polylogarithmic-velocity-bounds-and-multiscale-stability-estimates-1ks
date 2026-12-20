import KS.Stability.Estimates.WindowCost

open Set Filter MeasureTheory
open scoped BigOperators
namespace KS.Stability

/-- Return from the separately maximized cell masses to the same whole-line
energy. Local clocks and the background clock enter only through their integrals. -/
theorem return_to_window_energy {ι τ : Type*} [Countable ι] [MeasurableSpace τ]
    (μ : Measure τ) (b y : ι → τ → ℝ) (M : ι → ℝ) (B E : τ → ℝ)
    (w gB gb e₀ e₁ H : ℝ) (hw : 0 ≤ w) (hgB : 0 ≤ gB) (hgb : 0 ≤ gb)
    (hB : Integrable B μ) (hB₀ : 0 ≤ᵐ[μ] B) (hBg : (∫ t, B t ∂μ) ≤ gB)
    (hBE : Integrable (fun t => B t*E t) μ)
    (hE : ∀ᵐ t ∂μ, E t ≤ w*(∑' i, M i))
    (hb : ∀ i, Integrable (b i) μ) (hb₀ : ∀ i, 0 ≤ᵐ[μ] b i)
    (hg : ∀ i, (∫ t, b i t ∂μ) ≤ gb) (hy : ∀ i, AEStronglyMeasurable (y i) μ)
    (hyM : ∀ i, ∀ᵐ t ∂μ, (y i t)^2 ≤ M i) (hM : ∀ i, 0 ≤ M i) (hMs : Summable M)
    (hoccupation : (∑' i, M i) ≤ H*e₀)
    (hbalance : e₁-e₀ ≤ (∫ t, B t*E t ∂μ) + ∫ t, ∑' i, b i t*(y i t)^2 ∂μ) :
    e₁-e₀ ≤ (w*gB+gb)*H*e₀ := by
  have hfar := block_clock_cost μ b y M gb hb hb₀ hg hy hyM hM hMs
  have hback := integral_mono_ae hBE (hB.mul_const (w*∑' i, M i))
    (show ∀ᵐ t ∂μ, B t*E t ≤ B t*(w*∑' i, M i) from by
      filter_upwards [hB₀,hE] with t hz he using mul_le_mul_of_nonneg_left he hz)
  rw [integral_mul_const] at hback
  have hx := hback.trans (mul_le_mul_of_nonneg_right hBg (mul_nonneg hw (tsum_nonneg hM)))
  calc
    e₁-e₀ ≤ _ := hbalance.trans (add_le_add hx hfar)
    _ = (w*gB+gb)*(∑' i, M i) := by ring
    _ ≤ (w*gB+gb)*(H*e₀) := mul_le_mul_of_nonneg_left hoccupation (by positivity)
    _ = _ := by ring

end KS.Stability