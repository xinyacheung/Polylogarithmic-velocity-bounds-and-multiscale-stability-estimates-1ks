import KS.Stability.Reverse.MeasurableRoughPair
import KS.Stability.Clamped.AdjointCurve
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_continuous_cell_mass {T : ℝ≥0}
    (c : TimeInterval T × ℝ → ℝ) (hc : Continuous c) (P : C(TimeInterval T,CellL2)) :
    Continuous (fun t => roughCellPair (fun y => c (t,y)) (P t) (P t)) := by
  let k : C(TimeInterval T × Icc (0:ℝ) 1,ℝ) := ⟨fun z => c (z.1,z.2.val),
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have H := P.continuous.inner ((cellMultiplication.continuous.comp k.curry.continuous).clm_apply P.continuous) (𝕜 := ℝ)
  apply H.congr
  intro t
  change inner ℝ (P t) (cellMultiplication (k.curry t) (P t))=_
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae (μ := cellMeasure)
  filter_upwards [cell_product_ae (k.curry t) (P t),ae_restrict_mem (μ := (volume:Measure ℝ))
    (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with y A hy
  have clip : (clipToInterval y).val=y := congrArg Subtype.val (projIcc_of_mem zero_le_one (mem_Icc_of_Ioc hy))
  change (cellMultiplication (k.curry t) (P t)) y=c (t,(clipToInterval y).val)*P t y at A
  simp only [Real.inner_apply,A,clip]
  ring
end KS.Stability
