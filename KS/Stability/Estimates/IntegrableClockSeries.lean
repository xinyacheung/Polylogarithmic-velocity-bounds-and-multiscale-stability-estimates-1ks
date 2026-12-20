import KS.Stability.Estimates.WindowCost

open Set Filter MeasureTheory ENNReal
open scoped ENNReal BigOperators
namespace KS.Stability

/-- Countable clock charges have an actual integrable density. -/
theorem integrable_clock_series {ι τ : Type*} [Countable ι] [MeasurableSpace τ]
    (μ : Measure τ) (f : ι → τ → ℝ) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ t, ‖f i t‖ ∂μ)) :
    Integrable (fun t => ∑' i, f i t) μ := by
  refine ⟨(AEMeasurable.tsum (fun i => (hi i).aemeasurable)).aestronglyMeasurable,?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)) _
  rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.enorm)]
  have he (i : ι) : ∫⁻ t, ‖f i t‖ₑ ∂μ = ‖∫ t, ‖f i t‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm, coe_nnreal_eq, coe_nnnorm]
    change ENNReal.ofReal (∫ t, ‖f i t‖ ∂μ) = ENNReal.ofReal ‖∫ t, ‖f i t‖ ∂μ‖
    rw [Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg (f i t)))]
  rw [funext he]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)).lt_top

end KS.Stability