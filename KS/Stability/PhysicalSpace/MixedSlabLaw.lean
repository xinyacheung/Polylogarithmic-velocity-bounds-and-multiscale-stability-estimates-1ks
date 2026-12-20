import KS.Stability.PhysicalSpace.ActualNestedSlabBalance
import KS.Stability.Estimates.MixedNestedIncrement
import KS.Stability.Estimates.FixedNestedTransferCost
import KS.Stability.Clamped.ReverseWallActualCost
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 650000 in
theorem physical_mixed_slab_law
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
    let E := fun r => inner ℝ (A r (U r)) (Y r)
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
      ∀ a b : ℝ,0<a → a≤b → b<T.val → E b-E a=(∫ r in a..b,inner ℝ (F r) (Q r))-(∫ r in a..b,inner ℝ (G r) (P r))+
        (∫ r in a..b,inner ℝ (wall r) (Y r)) := by
  intro D C θ U Y A E P Q wall
  obtain ⟨bc,cc,Hc⟩ := clamped_lower_coefficients φ hφ s hs _ _ D.child_pos vc ec
  obtain ⟨bm,cm,Hm⟩ := reverse_lower_coefficients φ hφ s hs _ _ D.mother_pos vm em
  refine ⟨bc,cc,bm,cm,Hc,Hm,?_⟩
  intro F B G a b ha hab hb
  have H := mixed_nested_pair_increment D C W V bc cc bm cm Hc Hm
    (fun t => hz t.val t.property) (fun t => hdz t.val t.property) (fun t => hddz t.val t.property)
  let c : CellCoeffs := ⟨fun y => q y.val,q.continuous.comp continuous_subtype_val⟩
  obtain ⟨hmeas,hI,hr,_⟩ := physical_nested_pair_traces D (cellMultiplication c) φ hφ s hs
    vc ec MU vm em MQ f g W V
  change AEStronglyMeasurable E volume at hmeas
  change ∀ a b,IntervalIntegrable E volume a b at hI
  change ∀ a : ℝ,0≤a → a<T.val → ContinuousWithinAt E (Ioi a) a at hr
  let J := fun h r => inner ℝ ((A (r+h)-A r) (U r)) (Y (r+h))
  have split := fun (h : ℝ) (hh : 0<h) => H h hh.le
  apply paired_slab_balance F G Q P E J _ a b T.val ha.le hab hb hmeas hI
    (hr a ha.le (hab.trans_lt hb)) (hr b (ha.le.trans hab) hb)
    (paired_split_integrability F G Q P E J a b T.val ha.le hab hb hI split) _ split
  have L := forward_reverse_fixed_cut_wall_cost_limit lm lc dm dc vm vc em ec MU MQ f g W V
    0 T.val a b le_rfl ha hab hb le_rfl hpos hsub hw q dq ddq hq hdq
  apply L.congr'
  filter_upwards [fixed_nested_transfer_cost lm lc dm dc hpos hsub q dq ddq hq hdq U Y a b ha.le hab hb] with h hh
  exact congrArg (fun z : ℝ => h⁻¹*z) hh.symm
end KS.Stability