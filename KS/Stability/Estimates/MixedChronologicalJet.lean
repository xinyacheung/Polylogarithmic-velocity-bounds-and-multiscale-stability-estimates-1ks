import KS.Stability.PhysicalSpace.ActualNestedPairIncrement
import KS.Stability.Estimates.MixedWallReverseJet
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ}
theorem mixed_chronological_reverse_wall_jet (W : NestedWallFamily T)
    (C : WallCutoffFamily T) {g : CellL2}
    (V : ReverseClampedEvolution φ hφ s l d v e M g)
    (hz : ∀ t,MixedWallSupport (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t) (C.test t))
    (hdz : ∀ t,MixedWallSupport (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t) (C.testFirst t))
    (hddz : ∀ t,MixedWallSupport (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t) (C.testSecond t)) :
    let p := fun r => V.physicalPath (projIcc 0 T.val T.property r)
    let z := timeReflection T.val (timeExtend V.ageCurvature)
    let dp := fun r => cellVolterra (z r)
    ∀ᵐ r ∂timeMeasure T,CellZeroTraceJet (W.reverseValue C.value p r)
      (W.reverseGradient C.value C.first p dp r)
      (W.reverseCurvature C.value C.first C.second p dp z r) := by
  filter_upwards [chronological_reverse_jet V] with r hr
  let t := projIcc 0 T.val T.property r
  have H := mixed_reverse_cutoff_zero_trace_jet (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t)
    (W.child_pos t) (W.mother_pos t) (W.nested t) hr (C.test t) (C.testFirst t) (C.testSecond t)
    (C.deriv t) (C.derivFirst t) (hz t) (hdz t) (hddz t)
  dsimp only [NestedWallFamily.reverseValue,NestedWallFamily.reverseGradient,
    NestedWallFamily.reverseCurvature,NestedWallFamily.reverseRatio]
  rw [C.value_eq t,C.first_eq t,C.second_eq t]
  exact H

end KS.Stability