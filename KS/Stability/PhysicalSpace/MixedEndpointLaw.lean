import KS.Stability.PhysicalSpace.MixedSlabLaw
import KS.Stability.PhysicalSpace.NestedEndpoints
import KS.Stability.Clamped.ReverseWallActualDensity
import KS.Stability.Estimates.MixedNestedIncrement
import KS.Stability.Estimates.FixedNestedTransferCost
import KS.Stability.Clamped.ReverseWallActualCost
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 650000 in
theorem physical_mixed_endpoint_law
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec MU MQ : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec MU f)
    (V : ReverseClampedEvolution φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em MQ g)
    (hs : 0<s)
    (hpos : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo 0 T.val,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    (hz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) (dc t) (lm t) (dm t) q) (hdz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) (dc t) (lm t) (dm t) dq)
    (hddz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) (dc t) (lm t) (dm t) ddq) :
    let D := fixedNestedFamily lm lc dm dc hpos hsub
    let C : WallCutoffFamily T := fixedNestedCutoff q dq ddq hq hdq
    let θ := projIcc 0 T.val T.property
    let U := fun r => W.path (θ r)
    let Y := fun r => V.physicalPath (θ r)
    let A := nestedPairTransfer D C
    let _E := fun r => inner ℝ (A r (U r)) (Y r)
    let P := nestedPairP D C W
    let Q := nestedPairQ D C V
    let wall := fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U
      (fun r => cellVolterra (W.curvature r)) (fun r => W.curvature r)
    ∃ bc cc bm cm : C(TimeInterval T,CellCoeffs),
      (∀ t (y : Icc (0:ℝ) 1), bc t y= -(vc+ec*y.val-physicalKSHeightSlope φ hφ (s+t.val)
        (D.childLeft t+D.childWidth t*y.val))/D.childWidth t ∧
        cc t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (D.childLeft t+D.childWidth t*y.val)-ec/(2*D.childWidth t)) ∧
      (∀ t (y : Icc (0:ℝ) 1),bm t y=(vm+em*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (D.motherLeft (timeReverse T t)+D.motherWidth (timeReverse T t)*y.val))/D.motherWidth (timeReverse T t) ∧
        cm t y=em/(2*D.motherWidth (timeReverse T t))) ∧
      let F := globalOperatorForce (explicitCurvatureTimeGenerator D.childWidth D.child_pos bc cc) W.curvature
      let B := explicitCurvatureTimeGenerator (D.motherWidth.comp (timeReverse T))
        (fun t => D.mother_pos (timeReverse T t)) bm cm
      let G := timeReflection T.val (globalOperatorForce B V.ageCurvature)
      inner ℝ (D.forward ⟨T.val,T.property,le_rfl⟩ (cellMulC q (W.path ⟨T.val,T.property,le_rfl⟩))) g -
      inner ℝ (D.forward ⟨0,le_rfl,T.property⟩ (cellMulC q f)) (V.physicalPath ⟨0,le_rfl,T.property⟩) =
        ∫ r in 0..T.val,inner ℝ (F r) (Q r)-inner ℝ (G r) (P r)+inner ℝ (wall r) (Y r) := by
  intro D C θ U Y A E P Q wall
  obtain ⟨bc,cc,bm,cm,Hc,Hm,H⟩ := physical_mixed_slab_law lm lc dm dc vm vc em ec MU MQ f g W V
    hs hpos hsub hw q dq ddq hq hdq hz hdz hddz
  refine ⟨bc,cc,bm,cm,Hc,Hm,?_⟩
  intro F B G
  let J := fun r => inner ℝ (wall r) (Y r)
  have hi : IntervalIntegrable J volume 0 T.val :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr
      (forward_reverse_wall_density_integrable lm lc dm dc vm vc em ec MU MQ f g W V
        hpos hsub hw q dq ddq hq hdq)
  exact physical_nested_endpoints D (cellMulC q) φ hφ s hs vc ec MU vm em MQ f g W V F G Q P J hi H
end KS.Stability
