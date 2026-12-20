import KS.Stability.Estimates.WholeMassFromPeaks

open Set Filter MeasureTheory
open scoped NNReal BigOperators Function
namespace KS.Stability

/-- Integrated balance on the actual continuous physical path, with a single
energy comparison at the initial endpoint. The gain vanishes at zero cost. -/
theorem one_window_from_occupation {ι : Type*} [Countable ι] {T : ℝ≥0}
    (S : ι → Set ℝ) (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S))
    (hcover : (⋃ i, S i) = univ) (P : C(TimeInterval T,L2))
    (μ : Measure ℝ) (θ : ℝ → TimeInterval T) (hθ : Measurable θ)
    (b : ι → ℝ → ℝ) (B E : ℝ → ℝ) (w v gB gb e₀ e₁ K : ℝ)
    (hw : 0 < w) (hv : 0 ≤ v) (hgB : 0 ≤ gB) (hgb : 0 ≤ gb) (hK : 0 ≤ K)
    (hB : Integrable B μ) (hB₀ : 0 ≤ᵐ[μ] B) (hBg : (∫ t, B t ∂μ) ≤ gB)
    (hBE : Integrable (fun t => B t*E t) μ)
    (hb : ∀ i, Integrable (b i) μ) (hb₀ : ∀ i, 0 ≤ᵐ[μ] b i)
    (hg : ∀ i, (∫ t, b i t ∂μ) ≤ gb)
    (hE : ∀ᵐ t ∂μ, E t ≤ v*‖P (θ t)‖^2)
    (t₀ : TimeInterval T) (hinit : w*‖P t₀‖^2 ≤ e₀) :
    let Y := fun i z => ‖blockProjection (S i) (hm i) (P z)‖
    let m := fun i => ⨆ z, Y i z
    Summable (fun i => (m i)^2) →
    (∑' i, (m i)^2) ≤ K*‖P t₀‖^2 →
    e₁-e₀ ≤ (∫ t, B t*E t ∂μ) + (∫ t, ∑' i, b i t*(Y i (θ t))^2 ∂μ) →
    e₁-e₀ ≤ (v*gB+gb)*(K/w)*e₀ := by
  intro Y m hs hocc hbalance
  have H := whole_mass_from_peaks S hm hd hcover P hs
  apply return_to_window_energy μ b (fun i t => Y i (θ t)) (fun i => (m i)^2)
    B E v gB gb e₀ e₁ (K/w) hv hgB hgb hB hB₀ hBg hBE _ hb hb₀ hg _ _
    (fun _ => sq_nonneg _) hs _ hbalance
  · filter_upwards [hE] with t ht using ht.trans (mul_le_mul_of_nonneg_left (H (θ t)).2 hv)
  · intro i
    exact ((((blockProjection (S i) (hm i)).continuous.comp P.continuous).norm.measurable).comp hθ).aestronglyMeasurable
  · exact fun i => Filter.Eventually.of_forall fun t => (H (θ t)).1 i
  · have H₀ := (le_div_iff₀ hw).mpr (by simpa only [mul_comm w] using hinit)
    calc
      _ ≤ _ := hocc
      _ ≤ K*(e₀/w) := mul_le_mul_of_nonneg_left H₀ hK
      _ = _ := by ring

end KS.Stability