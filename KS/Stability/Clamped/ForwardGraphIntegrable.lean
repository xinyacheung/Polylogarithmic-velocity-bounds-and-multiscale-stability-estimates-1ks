import KS.Stability.Reverse.ContinuousCellMass
import KS.Stability.JointWalls.WallTransferTimeProfiles
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Uniform boundedness on the compact time-cell cylinder gives qualitative
integrability for the physical jets, including the curvature's L² time trace. -/
theorem actual_forward_graph_integrable {T : ℝ≥0}
    (c : TimeInterval T × ℝ → ℝ) (hc : Continuous c) (u : ℝ → CellL2)
    (hu : MemLp u 2 (timeMeasure T)) :
    Integrable (fun r => roughCellPair (fun y => c (projIcc 0 T.val T.property r,y))
      (u r) (u r)) (timeMeasure T) := by
  let k : C(TimeInterval T × Icc (0:ℝ) 1,ℝ) := ⟨fun z => c (z.1,z.2.val),
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let q := fun r => k.curry (projIcc 0 T.val T.property r)
  let v := fun r => cellMultiplication (q r) (u r)
  have hv : MemLp v 2 (timeMeasure T) := time_multiplier_memLp k.curry u hu
  have I := L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)
  apply I.congr
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with r h₁ h₂
  rw [h₁,h₂,MeasureTheory.L2.inner_def]
  apply integral_congr_ae (μ := cellMeasure)
  filter_upwards [cell_product_ae (q r) (u r),ae_restrict_mem (μ := (volume:Measure ℝ))
    (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with y A hy
  have clip : (clipToInterval y).val=y := congrArg Subtype.val (projIcc_of_mem zero_le_one (mem_Icc_of_Ioc hy))
  change (v r) y=c (projIcc 0 T.val T.property r,(clipToInterval y).val)*u r y at A
  simp only [Real.inner_apply,A,clip]
  ring
end KS.Stability