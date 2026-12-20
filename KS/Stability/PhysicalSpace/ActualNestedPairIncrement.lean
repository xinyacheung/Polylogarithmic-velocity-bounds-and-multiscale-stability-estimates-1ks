import KS.Stability.JointWalls.WallTransferActualJets
import KS.Stability.Estimates.ChronologicalPhysicalLaws
import KS.Stability.Estimates.PairedPathSlab

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
  (D : NestedWallFamily T) (C : WallCutoffFamily T)
  {vc ec Mc vm em Mm : ℝ} {f g : CellL2}
  (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec Mc f)
  (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em Mm g)

/-- The actual transfer, with the same walls and cutoff as both test jets. -/
noncomputable def nestedPairTransfer (r : ℝ) : CellL2 →L[ℝ] CellL2 :=
  let t := projIcc 0 T.val T.property r
  wallTransfer (D.childLeft t) (D.childWidth t) (D.motherLeft t)
    (D.motherWidth t) (C.value t)

noncomputable def nestedPairPProfile : ℝ → CellL2 :=
  D.forwardCurvature C.value C.first C.second
    (fun r => W.path (projIcc 0 T.val T.property r))
    (fun r => cellVolterra (W.curvature r)) W.curvature

noncomputable def nestedPairQProfile : ℝ → CellL2 :=
  let z := timeReflection T.val (timeExtend V.ageCurvature)
  D.reverseCurvature C.value C.first C.second
    (fun r => V.physicalPath (projIcc 0 T.val T.property r))
    (fun r => cellVolterra (z r)) z

theorem nested_pair_p_memLp :
    MemLp (nestedPairPProfile D C W) 2 (timeMeasure T) :=
  (actual_wall_curvature_profiles_memLp D W C.value C.first C.second).1

theorem nested_pair_q_memLp :
    MemLp (nestedPairQProfile D C V) 2 (timeMeasure T) :=
  (chronological_reverse_wall_profiles_memLp D C V).2.2

/-- Zero extension is performed only after the actual receiving curvature
has been identified and shown square integrable on the physical slab. -/
noncomputable def nestedPairP : Lp CellL2 2 (volume : Measure ℝ) :=
  timeExtend ((nested_pair_p_memLp D C W).toLp _)

noncomputable def nestedPairQ : Lp CellL2 2 (volume : Measure ℝ) :=
  timeExtend ((nested_pair_q_memLp D C V).toLp _)

theorem nested_pair_p_ae :
    nestedPairP D C W =ᵐ[timeMeasure T] nestedPairPProfile D C W :=
  (time_extend_restrict _).trans (nested_pair_p_memLp D C W).coeFn_toLp

theorem nested_pair_q_ae :
    nestedPairQ D C V =ᵐ[timeMeasure T] nestedPairQProfile D C V :=
  (time_extend_restrict _).trans (nested_pair_q_memLp D C V).coeFn_toLp

theorem nested_pair_p_reconstruct :
    ∀ᵐ r ∂timeMeasure T,
      nestedPairTransfer D C r (W.path (projIcc 0 T.val T.property r))=
        curvatureReconstruct (nestedPairP D C W r) := by
  filter_upwards [actual_forward_wall_time_jet D C W,nested_pair_p_ae D C W] with r hj hp
  rw [hp]
  exact (zero_jet_reconstruction hj).symm

theorem nested_pair_q_reconstruct
    (hz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.test t x=0)
    (hdz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testFirst t x=0)
    (hddz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testSecond t x=0) :
    ∀ᵐ r ∂timeMeasure T,
      (ContinuousLinearMap.adjoint (nestedPairTransfer D C r))
        (V.physicalPath (projIcc 0 T.val T.property r))=
          curvatureReconstruct (nestedPairQ D C V r) := by
  filter_upwards [chronological_reverse_wall_time_jet D C V hz hdz hddz,
    nested_pair_q_ae D C V] with r hj hq
  rw [hq]
  exact (reverse_profile_eq_adjoint D C
    (fun t => V.physicalPath (projIcc 0 T.val T.property t)) r).symm.trans
    (zero_jet_reconstruction hj).symm

/-- Actual forward/reverse KS paths on the same physical slab. The forces
are the original generators, not abstract increment hypotheses. P receives
the forward path in the mother cell; Q receives the reverse physical path
in the child cell. The full wall difference remains on the right. -/
theorem actual_nested_pair_increment
    (bc cc bm cm : C(TimeInterval T,CellCoeffs))
    (hcf : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      bc t y= -(vc+ec*y.val-physicalKSHeightSlope φ hφ (s+t.val)
        (D.childLeft t+D.childWidth t*y.val))/D.childWidth t ∧
      cc t y=deriv (physicalKSHeightSlope φ hφ (s+t.val))
        (D.childLeft t+D.childWidth t*y.val)-ec/(2*D.childWidth t))
    (hcg : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      bm t y=(vm+em*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (D.motherLeft (timeReverse T t)+D.motherWidth (timeReverse T t)*y.val))/
          D.motherWidth (timeReverse T t) ∧
      cm t y=em/(2*D.motherWidth (timeReverse T t)))
    (hz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.test t x=0)
    (hdz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testFirst t x=0)
    (hddz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testSecond t x=0) :
    let F := globalOperatorForce
      (explicitCurvatureTimeGenerator D.childWidth D.child_pos bc cc) W.curvature
    let B := explicitCurvatureTimeGenerator
      (D.motherWidth.comp (timeReverse T))
      (fun t => D.mother_pos (timeReverse T t)) bm cm
    let G := timeReflection T.val (globalOperatorForce B V.ageCurvature)
    let U := fun r => W.path (projIcc 0 T.val T.property r)
    let Y := fun r => V.physicalPath (projIcc 0 T.val T.property r)
    let A := nestedPairTransfer D C
    let P := nestedPairP D C W
    let Q := nestedPairQ D C V
    ∀ h : ℝ,0≤h → ∀ᵐ r ∂(volume : Measure ℝ),
      r ∈ Ioc 0 T.val → r+h ∈ Ioc 0 T.val →
      inner ℝ (A (r+h) (U (r+h))) (Y (r+h))-inner ℝ (A r (U r)) (Y r)=
        inner ℝ (∫ z in r..(r+h),F z) (Q (r+h))-
        inner ℝ (∫ z in r..(r+h),G z) (P r)+
        inner ℝ ((A (r+h)-A r) (U r)) (Y (r+h)) := by
  intro F B G U Y A P Q
  have HF := forward_chronological_form φ hφ s D.childLeft D.childWidth
    D.child_pos vc ec Mc f W bc cc hcf
  have HG := reverse_chronological_form φ hφ s D.motherLeft D.motherWidth
    D.mother_pos vm em Mm g V bm cm hcg
  have hU : ∀ t u : ℝ,t ∈ Icc 0 T.val → u ∈ Icc 0 T.val → t≤u →
      cellResolventD2 (U u-U t)=∫ z in t..u,F z := by
    intro t u ht hu _
    change cellResolventD2
      (W.path (projIcc 0 T.val T.property u)-W.path (projIcc 0 T.val T.property t))=_
    rw [projIcc_of_mem T.property hu,projIcc_of_mem T.property ht]
    exact HF.1 ⟨t,ht⟩ ⟨u,hu⟩
  have hV : ∀ t u : ℝ,t ∈ Icc 0 T.val → u ∈ Icc 0 T.val → t≤u →
      cellResolventD2 (Y u-Y t)=-(∫ z in t..u,G z) := by
    intro t u ht hu _
    change cellResolventD2
      (V.physicalPath (projIcc 0 T.val T.property u)-V.physicalPath (projIcc 0 T.val T.property t))=_
    rw [projIcc_of_mem T.property hu,projIcc_of_mem T.property ht]
    exact HG.1 ⟨t,ht⟩ ⟨u,hu⟩
  have hp : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T.val →
      A r (U r)=curvatureReconstruct (P r) :=
    (ae_restrict_iff' measurableSet_Ioc).mp (nested_pair_p_reconstruct D C W)
  have hq : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T.val →
      (ContinuousLinearMap.adjoint (A r)) (Y r)=curvatureReconstruct (Q r) :=
    (ae_restrict_iff' measurableSet_Ioc).mp (nested_pair_q_reconstruct D C V hz hdz hddz)
  exact fun h hh => paired_path_slab_increment T.val U Y A F G P Q hU hV hp hq h hh

end KS.Stability
