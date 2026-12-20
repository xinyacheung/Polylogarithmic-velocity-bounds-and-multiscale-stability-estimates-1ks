import KS.Stability.Estimates.IntegratedCurvaturePair
import KS.Stability.Estimates.PairedCurvatureIncrement
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The non-geometric terms in a mother/child cutoff difference quotient.
The child force acts on the shifted child test, the reverse physical force
comes with minus sign and acts on the unshifted mother test. -/
theorem paired_time_form_limits (F G Q P : Lp CellL2 2 (volume : Measure ℝ))
    (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun h : ℝ =>
      h⁻¹*(∫ r in a..b,inner ℝ (∫ t in r..(r+h),F t) (Q (r+h))) -
      h⁻¹*(∫ r in a..b,inner ℝ (∫ t in r..(r+h),G t) (P r)))
      (𝓝[>] 0) (𝓝 ((∫ r in a..b,inner ℝ (F r) (Q r))-(∫ r in a..b,inner ℝ (G r) (P r)))) := by
  have H := ((timeTranslation Q).continuous.continuousAt (x := (0:ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [time_translation_zero] at H
  have L := integrated_curvature_pair F Q (timeTranslation Q) H a b hab
  have R := integrated_curvature_pair G P (fun _ => P) tendsto_const_nhds a b hab
  refine (L.sub R).congr (fun h => ?_)
  congr 2
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioc a b) (time_translation_ae Q h)] with r hr
  rw [hr]
end KS.Stability