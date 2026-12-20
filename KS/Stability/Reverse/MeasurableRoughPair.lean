import KS.Stability.Estimates.StrongJetPairing
import KS.Stability.Estimates.WeakTestDensityLimit

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace KS.Stability

/-- Pair a jointly measurable spatial multiplier with an actual continuous
L² path. No joint pointwise representative of the L² path is required. -/
theorem reverse_measurable_rough_pair {T : ℝ≥0}
    (c : TimeInterval T × ℝ → ℝ) (hc : Measurable c)
    (hb : ∀ t,MemLp (fun y => c (t,y)) ∞ cellMeasure)
    (P : C(TimeInterval T,CellL2)) :
    Measurable (fun t => roughCellPair (fun y => c (t,y)) (P t) (P t)) := by
  let U := fun i t : TimeInterval T => ∫ y,c (t,y)*(P i y)*(P i y) ∂cellMeasure
  have H (t : TimeInterval T) : Continuous (fun i => U i t) := by
    apply continuous_iff_continuousAt.mpr
    intro i
    exact strong_jet_pairing cellMeasure (fun y => c (t,y)) (hb t) P P (P i) (P i)
      (P.continuous.tendsto i) (P.continuous.tendsto i)
  have M (i : TimeInterval T) : Measurable (U i) := by
    have py : Measurable (fun z : TimeInterval T × ℝ => P i z.2) := (Lp.stronglyMeasurable (P i)).measurable.comp measurable_snd
    exact (((hc.mul py).mul py).stronglyMeasurable.integral_prod_right').measurable
  have D := (measurable_uncurry_of_continuous_of_measurable H M).comp (measurable_id.prodMk measurable_id)
  convert D using 1
  funext t
  unfold roughCellPair
  apply integral_congr_ae
  exact .of_forall (fun y => (mul_assoc _ _ _).symm)
end KS.Stability
