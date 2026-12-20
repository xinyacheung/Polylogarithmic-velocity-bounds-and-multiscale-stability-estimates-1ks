import KS.Stability.JointWalls.WallTransferTimeProfiles
import KS.Stability.Estimates.ChronologicalReverseJet

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

/-- A genuine continuous cutoff family together with its two spatial jets.
Time continuity is required only in the compact cell coefficient norms. -/
structure WallCutoffFamily (T : ℝ≥0) where
  value : C(TimeInterval T,CellCoeffs)
  first : C(TimeInterval T,CellCoeffs)
  second : C(TimeInterval T,CellCoeffs)
  test : TimeInterval T → C(ℝ,ℝ)
  testFirst : TimeInterval T → C(ℝ,ℝ)
  testSecond : TimeInterval T → C(ℝ,ℝ)
  value_eq : ∀ t,value t=⟨fun y => test t y.val,(test t).continuous.comp continuous_subtype_val⟩
  first_eq : ∀ t,first t=⟨fun y => testFirst t y.val,(testFirst t).continuous.comp continuous_subtype_val⟩
  second_eq : ∀ t,second t=⟨fun y => testSecond t y.val,(testSecond t).continuous.comp continuous_subtype_val⟩
  deriv : ∀ t x,HasDerivAt (test t) (testFirst t x) x
  derivFirst : ∀ t x,HasDerivAt (testFirst t) (testSecond t x) x

namespace NestedWallFamily
variable (W : NestedWallFamily T)

noncomputable def forwardValue (q : C(TimeInterval T,CellCoeffs))
    (p : ℝ → CellL2) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  W.forward t (cellMultiplication (q t) (p r))

noncomputable def forwardGradient (q dq : C(TimeInterval T,CellCoeffs))
    (p dp : ℝ → CellL2) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  W.forwardRatio t • W.forward t
    (cellMultiplication (q t) (dp r)+cellMultiplication (dq t) (p r))

noncomputable def reverseValue (q : C(TimeInterval T,CellCoeffs))
    (p : ℝ → CellL2) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  cellMultiplication (q t) (W.reverse t (p r))

noncomputable def reverseGradient (q dq : C(TimeInterval T,CellCoeffs))
    (p dp : ℝ → CellL2) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  cellMultiplication (dq t) (W.reverse t (p r))+
    W.reverseRatio t • cellMultiplication (q t) (W.reverse t (dp r))

theorem forwardValue_memLp (q : C(TimeInterval T,CellCoeffs)) (p : ℝ → CellL2)
    (hp : MemLp p 2 (timeMeasure T)) :
    MemLp (W.forwardValue q p) 2 (timeMeasure T) :=
  W.forward_memLp _ (time_multiplier_memLp q p hp)

theorem forwardGradient_memLp (q dq : C(TimeInterval T,CellCoeffs)) (p dp : ℝ → CellL2)
    (hp : MemLp p 2 (timeMeasure T)) (hdp : MemLp dp 2 (timeMeasure T)) :
    MemLp (W.forwardGradient q dq p dp) 2 (timeMeasure T) :=
  time_scalar_memLp W.forwardRatio _ (W.forward_memLp _
    ((time_multiplier_memLp q dp hdp).add (time_multiplier_memLp dq p hp)))

theorem reverseValue_memLp (q : C(TimeInterval T,CellCoeffs)) (p : ℝ → CellL2)
    (hp : MemLp p 2 (timeMeasure T)) :
    MemLp (W.reverseValue q p) 2 (timeMeasure T) :=
  time_multiplier_memLp q _ (W.reverse_memLp p hp)

theorem reverseGradient_memLp (q dq : C(TimeInterval T,CellCoeffs)) (p dp : ℝ → CellL2)
    (hp : MemLp p 2 (timeMeasure T)) (hdp : MemLp dp 2 (timeMeasure T)) :
    MemLp (W.reverseGradient q dq p dp) 2 (timeMeasure T) :=
  (time_multiplier_memLp dq _ (W.reverse_memLp p hp)).add
    (time_scalar_memLp W.reverseRatio _ (time_multiplier_memLp q _ (W.reverse_memLp dp hdp)))

end NestedWallFamily

variable {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- The time profiles are exactly the spatial derivatives proved for the
same actual path. All coefficients are evaluated at the same clipped time. -/
theorem actual_forward_wall_time_jet (W : NestedWallFamily T)
    (C : WallCutoffFamily T) (V : ClampedEvolution φ hφ s l d v e M f) :
    let p := fun r => V.path (projIcc 0 T.val T.property r)
    let dp := fun r => cellVolterra (V.curvature r)
    ∀ᵐ r ∂timeMeasure T,CellZeroTraceJet (W.forwardValue C.value p r)
      (W.forwardGradient C.value C.first p dp r)
      (W.forwardCurvature C.value C.first C.second p dp V.curvature r) := by
  filter_upwards [clamped_curvature_zero_trace_jet V] with r hr
  let t := projIcc 0 T.val T.property r
  have H := wall_transfer_cutoff_jet (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t)
    (W.child_pos t) (W.mother_pos t) (W.nested t) hr (C.test t) (C.testFirst t) (C.testSecond t)
    (C.deriv t) (C.derivFirst t)
  dsimp only [NestedWallFamily.forwardValue,NestedWallFamily.forwardGradient,
    NestedWallFamily.forwardCurvature,NestedWallFamily.forwardRatio]
  rw [C.value_eq t,C.first_eq t,C.second_eq t]
  exact H

theorem forward_path_reverse_wall_time_jet (W : NestedWallFamily T)
    (C : WallCutoffFamily T) (V : ClampedEvolution φ hφ s l d v e M f)
    (hz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.test t x=0)
    (hdz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testFirst t x=0)
    (hddz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testSecond t x=0) :
    let p := fun r => V.path (projIcc 0 T.val T.property r)
    let dp := fun r => cellVolterra (V.curvature r)
    ∀ᵐ r ∂timeMeasure T,CellZeroTraceJet (W.reverseValue C.value p r)
      (W.reverseGradient C.value C.first p dp r)
      (W.reverseCurvature C.value C.first C.second p dp V.curvature r) := by
  filter_upwards [clamped_curvature_zero_trace_jet V] with r hr
  let t := projIcc 0 T.val T.property r
  have H := wall_reverse_cutoff_zero_trace_jet (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t)
    (W.child_pos t) (W.mother_pos t) (W.nested t) hr (C.test t) (C.testFirst t) (C.testSecond t)
    (C.deriv t) (C.derivFirst t) (hz t) (hdz t) (hddz t)
  dsimp only [NestedWallFamily.reverseValue,NestedWallFamily.reverseGradient,
    NestedWallFamily.reverseCurvature,NestedWallFamily.reverseRatio]
  rw [C.value_eq t,C.first_eq t,C.second_eq t]
  exact H

theorem actual_wall_all_time_profiles_memLp (W : NestedWallFamily T)
    (C : WallCutoffFamily T) (V : ClampedEvolution φ hφ s l d v e M f) :
    let p := fun r => V.path (projIcc 0 T.val T.property r)
    let dp := fun r => cellVolterra (V.curvature r)
    MemLp (W.forwardValue C.value p) 2 (timeMeasure T) ∧
    MemLp (W.forwardGradient C.value C.first p dp) 2 (timeMeasure T) ∧
    MemLp (W.forwardCurvature C.value C.first C.second p dp V.curvature) 2 (timeMeasure T) ∧
    MemLp (W.reverseValue C.value p) 2 (timeMeasure T) ∧
    MemLp (W.reverseGradient C.value C.first p dp) 2 (timeMeasure T) ∧
    MemLp (W.reverseCurvature C.value C.first C.second p dp V.curvature) 2 (timeMeasure T) := by
  have hp := actual_clamped_path_memLp V
  have hdp := time_volterra_memLp _ (Lp.memLp V.curvature)
  exact ⟨W.forwardValue_memLp C.value _ hp,W.forwardGradient_memLp C.value C.first _ _ hp hdp,
    W.forwardCurvature_memLp C.value C.first C.second _ _ _ hp hdp (Lp.memLp V.curvature),
    W.reverseValue_memLp C.value _ hp,W.reverseGradient_memLp C.value C.first _ _ hp hdp,
    W.reverseCurvature_memLp C.value C.first C.second _ _ _ hp hdp (Lp.memLp V.curvature)⟩


theorem forward_profile_eq_transfer (W : NestedWallFamily T)
    (q : C(TimeInterval T,CellCoeffs)) (p : ℝ → CellL2) (r : ℝ) :
    let t := projIcc 0 T.val T.property r
    W.forwardValue q p r=wallTransfer (W.childLeft t) (W.childWidth t)
      (W.motherLeft t) (W.motherWidth t) (q t) (p r) := rfl

theorem reverse_profile_eq_adjoint (W : NestedWallFamily T)
    (C : WallCutoffFamily T) (p : ℝ → CellL2) (r : ℝ) :
    let t := projIcc 0 T.val T.property r
    W.reverseValue C.value p r=ContinuousLinearMap.adjoint
      (wallTransfer (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t) (C.value t)) (p r) := by
  intro t
  dsimp only [NestedWallFamily.reverseValue]
  rw [C.value_eq t]
  exact (wall_transfer_adjoint_cutoff _ _ _ _ (C.test t) (p r)).symm

theorem reverse_physical_curvature_memLp {g : CellL2}
    (V : ReverseClampedEvolution φ hφ s l d v e M g) :
    MemLp (timeReflection T.val (timeExtend V.ageCurvature) : ℝ → CellL2)
      2 (timeMeasure T) :=
  MemLp.mono_measure Measure.restrict_le_self (Lp.memLp _)

theorem reverse_physical_path_memLp {g : CellL2}
    (V : ReverseClampedEvolution φ hφ s l d v e M g) :
    MemLp (fun r => V.physicalPath (projIcc 0 T.val T.property r)) 2 (timeMeasure T) := by
  have hz := reverse_physical_curvature_memLp V
  apply (time_volterra_memLp _ (time_volterra_memLp _ hz)).ae_eq
  filter_upwards [chronological_reverse_jet V] with r hr
  exact (zero_derivative_eq_volterra hr.1).symm

/-- Reverse profiles use the real physical-time path and the reflected AGE
curvature, evaluated at that same physical time. No age/physical-time swap
is hidden in the transfer wall family or cutoff coefficients. -/
theorem chronological_reverse_wall_time_jet (W : NestedWallFamily T)
    (C : WallCutoffFamily T) {g : CellL2}
    (V : ReverseClampedEvolution φ hφ s l d v e M g)
    (hz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.test t x=0)
    (hdz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testFirst t x=0)
    (hddz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testSecond t x=0) :
    let p := fun r => V.physicalPath (projIcc 0 T.val T.property r)
    let z := timeReflection T.val (timeExtend V.ageCurvature)
    let dp := fun r => cellVolterra (z r)
    ∀ᵐ r ∂timeMeasure T,CellZeroTraceJet (W.reverseValue C.value p r)
      (W.reverseGradient C.value C.first p dp r)
      (W.reverseCurvature C.value C.first C.second p dp z r) := by
  filter_upwards [chronological_reverse_jet V] with r hr
  let t := projIcc 0 T.val T.property r
  have H := wall_reverse_cutoff_zero_trace_jet (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t)
    (W.child_pos t) (W.mother_pos t) (W.nested t) hr (C.test t) (C.testFirst t) (C.testSecond t)
    (C.deriv t) (C.derivFirst t) (hz t) (hdz t) (hddz t)
  dsimp only [NestedWallFamily.reverseValue,NestedWallFamily.reverseGradient,
    NestedWallFamily.reverseCurvature,NestedWallFamily.reverseRatio]
  rw [C.value_eq t,C.first_eq t,C.second_eq t]
  exact H

theorem chronological_reverse_wall_profiles_memLp (W : NestedWallFamily T)
    (C : WallCutoffFamily T) {g : CellL2}
    (V : ReverseClampedEvolution φ hφ s l d v e M g) :
    let p := fun r => V.physicalPath (projIcc 0 T.val T.property r)
    let z := timeReflection T.val (timeExtend V.ageCurvature)
    let dp := fun r => cellVolterra (z r)
    MemLp (W.reverseValue C.value p) 2 (timeMeasure T) ∧
    MemLp (W.reverseGradient C.value C.first p dp) 2 (timeMeasure T) ∧
    MemLp (W.reverseCurvature C.value C.first C.second p dp z) 2 (timeMeasure T) := by
  have hz := reverse_physical_curvature_memLp V
  have hp := reverse_physical_path_memLp V
  have hdp := time_volterra_memLp _ hz
  exact ⟨W.reverseValue_memLp C.value _ hp,W.reverseGradient_memLp C.value C.first _ _ hp hdp,
    W.reverseCurvature_memLp C.value C.first C.second _ _ _ hp hdp hz⟩

end KS.Stability
