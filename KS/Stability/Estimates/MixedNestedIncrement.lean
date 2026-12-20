import KS.Stability.Estimates.MixedChronologicalJet
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
  (D : NestedWallFamily T) (C : WallCutoffFamily T)
  {vc ec Mc vm em Mm : ℝ} {f g : CellL2}
  (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec Mc f)
  (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em Mm g)

theorem mixed_pair_q_reconstruct
    (hz : ∀ t,MixedWallSupport (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) (C.test t))
    (hdz : ∀ t,MixedWallSupport (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) (C.testFirst t))
    (hddz : ∀ t,MixedWallSupport (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) (C.testSecond t)) :
    ∀ᵐ r ∂timeMeasure T,
      (ContinuousLinearMap.adjoint (nestedPairTransfer D C r))
        (V.physicalPath (projIcc 0 T.val T.property r))=
          curvatureReconstruct (nestedPairQ D C V r) := by
  filter_upwards [mixed_chronological_reverse_wall_jet D C V hz hdz hddz,
    nested_pair_q_ae D C V] with r hj hq
  rw [hq]
  exact (reverse_profile_eq_adjoint D C
    (fun t => V.physicalPath (projIcc 0 T.val T.property t)) r).symm.trans
    (zero_jet_reconstruction hj).symm

theorem mixed_nested_pair_increment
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
    (hz : ∀ t,MixedWallSupport (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) (C.test t))
    (hdz : ∀ t,MixedWallSupport (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) (C.testFirst t))
    (hddz : ∀ t,MixedWallSupport (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) (C.testSecond t)) :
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
    (ae_restrict_iff' measurableSet_Ioc).mp (mixed_pair_q_reconstruct D C V hz hdz hddz)
  exact fun h hh => paired_path_slab_increment T.val U Y A F G P Q hU hV hp hq h hh

end KS.Stability