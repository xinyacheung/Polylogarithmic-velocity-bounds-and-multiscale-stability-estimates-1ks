import KS.Stability.Estimates.NestedMixedChronologicalShell
import KS.Stability.PhysicalSpace.MixedSlabLaw
import KS.Stability.Clamped.ReverseWallActualDensity
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 650000 in
theorem mixed_physical_shell_slab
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
    (hddz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) (dc t) (lm t) (dm t) ddq) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb : b<T.val) :

    let D := fixedNestedFamily lm lc dm dc hpos hsub
    let θ := projIcc 0 T.val T.property
    inner ℝ (D.forward (θ b) (cellMulC q (W.path (θ b)))) (V.physicalPath (θ b))-
      inner ℝ (D.forward (θ a) (cellMulC q (W.path (θ a)))) (V.physicalPath (θ a))=
      ∫ r in a..b,actualNestedShellDensity lm lc dm dc vm vc em ec MU MQ f g W V dq ddq r := by
  intro D θ
  obtain ⟨bc,cc,bm,cm,Hc,Hm,H⟩ := physical_mixed_slab_law lm lc dm dc vm vc em ec MU MQ f g W V
    hs hpos hsub hw q dq ddq hq hdq hz hdz hddz
  let C : WallCutoffFamily T := fixedNestedCutoff q dq ddq hq hdq
  let F := globalOperatorForce (explicitCurvatureTimeGenerator D.childWidth D.child_pos bc cc) W.curvature
  let B := explicitCurvatureTimeGenerator (D.motherWidth.comp (timeReverse T))
    (fun t => D.mother_pos (timeReverse T t)) bm cm
  let G := timeReflection T.val (globalOperatorForce B V.ageCurvature)
  let wall := fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq (fun r => W.path (θ r))
    (fun r => cellVolterra (W.curvature r)) (fun r => W.curvature r)
  let J := fun r => inner ℝ (wall r) (V.physicalPath (θ r))
  let P := nestedPairP D C W
  let Q := nestedPairQ D C V
  have hi : IntegrableOn J (Ioc 0 T.val) := forward_reverse_wall_density_integrable lm lc dm dc vm vc em ec
    MU MQ f g W V hpos hsub hw q dq ddq hq hdq
  have hI : Ioc a b⊆Ioc 0 T.val := fun _ hz => ⟨ha.trans hz.1,hz.2.trans hb.le⟩
  have hJ : IntervalIntegrable J volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.mono_set hI)
  have hF : IntervalIntegrable (fun r => inner ℝ (F r) (Q r)) volume a b :=
    (MeasureTheory.L2.integrable_inner F Q).intervalIntegrable
  have hG : IntervalIntegrable (fun r => inner ℝ (G r) (P r)) volume a b :=
    (MeasureTheory.L2.integrable_inner G P).intervalIntegrable
  have he := actual_mixed_nested_chronological_shell lm lc dm dc vm vc em ec MU MQ f g W V
    hs hpos hsub q dq ddq hq hdq hz hdz hddz bc cc bm cm Hc Hm
  have H' := H a b ha hab hb
  change _= (∫ r in a..b,inner ℝ (F r) (Q r))-(∫ r in a..b,inner ℝ (G r) (P r))+
    (∫ r in a..b,J r) at H'
  change _= _ at H'
  refine H'.trans ?_
  rw [← intervalIntegral.integral_sub hF hG,← intervalIntegral.integral_add (hF.sub hG) hJ,
    intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono hI le_rfl) he)

end KS.Stability
