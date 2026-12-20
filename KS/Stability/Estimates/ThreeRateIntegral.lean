import KS.Stability.Estimates.SplitIntegratedBalance

open MeasureTheory Set Filter
namespace KS.Stability

/-- Uniform short-window bound on the Gronwall rate for every source
index. Each of the three receiving coefficients can peak at a different time. -/
theorem three_rate_integral (μ : Measure ℝ) (B : ℝ → ℝ) (b : ℤ → ℝ → ℝ)
    (j : ℤ) (w gB gb : ℝ) (hw : 0 < w) (hgB : 0 ≤ gB) (hgb : 0 ≤ gb)
    (hB : Integrable B μ) (hb : ∀ i, Integrable (b i) μ)
    (HB : (∫ t, B t ∂μ) ≤ gB) (Hb : ∀ i, (∫ t, b i t ∂μ) ≤ gb) :
    let r := fun t => B t+(b (j-1) t+b j t+b (j+1) t)/w
    Integrable r μ ∧ (∫ t, r t ∂μ) ≤ (1+3/w)*(gB+gb) := by
  intro r
  have H := ((hb (j-1)).add (hb j)).add (hb (j+1))
  change Integrable (fun t => b (j-1) t+b j t+b (j+1) t) μ at H
  have H₂ : Integrable (fun t => b (j-1) t+b j t) μ := (hb _).add (hb _)
  refine ⟨hB.add (H.div_const w),?_⟩
  dsimp only [r]
  rw [integral_add hB (H.div_const w),integral_div]
  rw [integral_add H₂ (hb (j+1)),integral_add (hb (j-1)) (hb j)]
  have hs := div_le_div_of_nonneg_right (add_le_add (add_le_add (Hb (j-1)) (Hb j)) (Hb (j+1))) hw.le
  have hz : 0 ≤ 3/w*gB := by positivity
  apply (add_le_add HB hs).trans
  rw [show (1+3/w)*(gB+gb) = (gB+(gb+gb+gb)/w)+(3/w*gB+gb) by ring]
  exact le_add_of_nonneg_right (add_nonneg hz hgb)

end KS.Stability