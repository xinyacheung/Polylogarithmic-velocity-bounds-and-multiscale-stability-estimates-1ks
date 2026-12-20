import KS.Stability.Estimates.NestedMixedChronologicalShell
import KS.Stability.PhysicalSpace.MixedEndpointLaw
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 650000 in
theorem mixed_physical_shell_endpoints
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
    let S := actualNestedShellDensity lm lc dm dc vm vc em ec MU MQ f g W V dq ddq
    IntegrableOn S (Ioc 0 T.val) ∧
    inner ℝ (D.forward ⟨T.val,T.property,le_rfl⟩ (cellMulC q (W.path ⟨T.val,T.property,le_rfl⟩))) g -
      inner ℝ (D.forward ⟨0,le_rfl,T.property⟩ (cellMulC q f)) (V.physicalPath ⟨0,le_rfl,T.property⟩) =
        ∫ r in 0..T.val,S r := by
  intro D S
  obtain ⟨bc,cc,bm,cm,Hc,Hm,H⟩ := physical_mixed_endpoint_law lm lc dm dc vm vc em ec MU MQ f g W V
    hs hpos hsub hw q dq ddq hq hdq hz hdz hddz
  let C : WallCutoffFamily T := fixedNestedCutoff q dq ddq hq hdq
  let F := globalOperatorForce (explicitCurvatureTimeGenerator D.childWidth D.child_pos bc cc) W.curvature
  let B := explicitCurvatureTimeGenerator (D.motherWidth.comp (timeReverse T))
    (fun t => D.mother_pos (timeReverse T t)) bm cm
  let G := timeReflection T.val (globalOperatorForce B V.ageCurvature)
  let θ := projIcc 0 T.val T.property
  let wall := fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq (fun r => W.path (θ r))
    (fun r => cellVolterra (W.curvature r)) (fun r => W.curvature r)
  let J := fun r => inner ℝ (wall r) (V.physicalPath (θ r))
  let P := nestedPairP D C W
  let Q := nestedPairQ D C V
  let Z := fun r => inner ℝ (F r) (Q r)-inner ℝ (G r) (P r)+J r
  have he : Z =ᵐ[volume.restrict (Ioc 0 T.val)] S :=
    actual_mixed_nested_chronological_shell lm lc dm dc vm vc em ec MU MQ f g W V hs hpos hsub
      q dq ddq hq hdq hz hdz hddz bc cc bm cm Hc Hm
  have hi : IntegrableOn J (Ioc 0 T.val) := forward_reverse_wall_density_integrable lm lc dm dc vm vc em ec
    MU MQ f g W V hpos hsub hw q dq ddq hq hdq
  have hZ : IntegrableOn Z (Ioc 0 T.val) := (((MeasureTheory.L2.integrable_inner F Q).integrableOn).sub
      ((MeasureTheory.L2.integrable_inner G P).integrableOn)).add hi
  refine ⟨hZ.congr he,H.trans ?_⟩
  rw [intervalIntegral.integral_of_le T.property,intervalIntegral.integral_of_le T.property]
  exact integral_congr_ae he
end KS.Stability