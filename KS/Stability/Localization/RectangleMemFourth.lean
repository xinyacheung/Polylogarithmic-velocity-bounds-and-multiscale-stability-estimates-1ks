import KS.Stability.Localization.InteractionBoxExtension
import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
open scoped ENNReal
namespace KS.Stability
/-- Every genuine finite closed-box trace defines an L⁴ element for the
same open-left rectangle measure used by the local energy and increments. -/
theorem local_rectangle_mem_fourth (u : ℝ→ℝ→ℝ) (a b l h : ℝ) (ab : a≤b) (lh : l≤h)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc l h)) :
    MemLp (Function.uncurry u) 4 ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))) := by
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
  obtain ⟨U,cont,⟨A,_,cap⟩,agree⟩ := local_interaction_box_extension u ab lh cu
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  let : IsFiniteMeasure (volume.restrict (Ioc l h)) := ⟨by simp⟩
  have H : MemLp (Function.uncurry U) 4 μ := MemLp.of_bound cont.aestronglyMeasurable A
    (Eventually.of_forall (fun z => cap z.1 z.2))
  apply H.ae_eq
  dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  exact agree _ (mem_Icc_of_Ioc hz.1) _ (mem_Icc_of_Ioc hz.2)
end KS.Stability
