import KS.Stability.Estimates.GapRectangleFields

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- A continuous coefficient on a compact receiving box has a bounded
measurable representative there, even if its raw formula is only used
on that box. -/
theorem BoundedMeasurableOnRect.of_continuousOn_compact
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S) :
    BoundedMeasurableOnRect S f := by
  classical
  have ha := hf.abs
  obtain ⟨K,hK⟩ := hS.bddAbove_image ha
  have hd : MeasurableSet S := hS.isClosed.measurableSet
  have hi : Measurable (S.indicator f) := by
    change Measurable (S.piecewise f (fun _ => 0))
    exact hf.measurable_piecewise continuousOn_const hd
  refine ⟨S.indicator f,hi,fun _ hz => indicator_of_mem hz _,max 0 K,le_max_left _ _,?_⟩
  intro z hz
  exact (hK (mem_image_of_mem _ hz)).trans (le_max_right _ _)

/-- Restrict a compact-box coefficient to the genuine product measure
of a smaller receiving rectangle. -/
theorem BoundedMeasurableOnRect.integrable_on_restricted_product
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hS : IsCompact S)
    (hf : BoundedMeasurableOnRect S f) {I J : Set ℝ}
    (hSub : I ×ˢ J ⊆ S) :
    Integrable f ((volume.restrict I).prod (volume.restrict J)) := by
  rw [Measure.prod_restrict]
  change IntegrableOn f (I ×ˢ J) (volume : Measure (ℝ × ℝ))
  exact (hf.integrableOn hS).mono_set hSub


end KS.Stability
