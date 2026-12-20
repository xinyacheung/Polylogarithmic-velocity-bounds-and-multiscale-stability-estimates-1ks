import KS.Stability.PhysicalSpace.CurvatureTimeEquation
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
local instance : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure]⟩
theorem time_operator_memLp (A : GreenFamily T) (Z : TimeL2 T) :
    MemLp (fun r => A (projIcc 0 T.val T.property r) (Z r)) 2 (timeMeasure T) := by
  let θ := projIcc 0 T.val T.property
  have ha := A.continuous.comp (continuous_projIcc (h := T.property))
  have hm := (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
    (ha.stronglyMeasurable.prodMk (Lp.stronglyMeasurable Z))
  apply (Lp.memLp Z).of_le_mul hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro r
  exact ((A (θ r)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm (θ r)) (norm_nonneg _))

theorem time_operator_integrable (A : GreenFamily T) (Z : TimeL2 T) (t : TimeInterval T) :
    IntervalIntegrable (fun r => A (projIcc 0 T.val T.property r) (Z r)) volume 0 t.val := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).mpr
  exact ((time_operator_memLp A Z).integrable (by norm_num)).mono_measure
    (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) (Ioc_subset_Ioc_right t.property.2))

end KS.Stability