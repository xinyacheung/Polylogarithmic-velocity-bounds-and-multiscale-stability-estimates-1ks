import KS.Stability.Estimates.NestedChronologicalShell
import KS.Stability.Estimates.MixedWallReverseJet

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/- The algebra and actual wall force are unchanged. Only reverse-test
qualification is extended to walls inherited from the clamped mother. -/
theorem nested_mixed_genuine_weak_shell (lc dc lm dm : ℝ)
    (hc : 0<dc) (hm : 0<dm) (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm))
    (χ χ1 χ2 bc dbc bm : C(ℝ,ℝ)) (kc km : ℝ)
    (hχ : ∀ x, HasDerivAt χ (χ1 x) x) (hχ1 : ∀ x, HasDerivAt χ1 (χ2 x) x)
    (χz : MixedWallSupport lc dc lm dm χ)
    (χ1z : MixedWallSupport lc dc lm dm χ1)
    (χ2z : MixedWallSupport lc dc lm dm χ2)
    (hbc : ∀ x, HasDerivAt bc (dbc x) x)
    {p p1 p2 Q Q1 Q2 : CellL2}
    (HP : CellZeroTraceJet p p1 p2) (HQ : CellZeroTraceJet Q Q1 Q2) :
    let C := wallCoordinateTransfer lc dc lm dm
    let R := ContinuousLinearMap.adjoint C
    let q := R Q
    let q1 := (dc/dm) • R Q1
    let q2 := (dc/dm)^2 • R Q2
    let f := cellMulC χ p
    let f1 := cellMulC χ p1+cellMulC χ1 p
    let f2 := cellMulC χ p2+2 • cellMulC χ1 p1+cellMulC χ2 p
    let bmr := wallPullbackCoeff lc dc lm dm bm
    nestedForwardForm dc bc dbc kc p p2
      (cellMulC χ q) (cellMulC χ q1+cellMulC χ1 q)
      (cellMulC χ q2+2 • cellMulC χ1 q1+cellMulC χ2 q)
    -nestedReverseForm dm bm km Q Q2 (C f) ((dm/dc) • C f1) ((dm/dc)^2 • C f2)
    +inner ℝ (C ((km-kc) • f+cellMulC ((dm/dc) • bmr-bc) f1)) Q
    = -dc⁻¹^4*inner ℝ p2 (2 • cellMulC χ1 q1+cellMulC χ2 q)
      +dc⁻¹^4*inner ℝ (2 • cellMulC χ1 p1+cellMulC χ2 p) q2
      +dc⁻¹^2*(inner ℝ p1 (cellMulC χ1 q)-inner ℝ (cellMulC χ1 p) q1)
      -inner ℝ (cellMulC bc (cellMulC χ1 p)) q := by
  intro C R q q1 q2 f f1 f2 bmr
  have HF := wall_transfer_cutoff_jet lc dc lm dm hc hm hsub HP χ χ1 χ2 hχ hχ1
  have HF' : CellZeroTraceJet (C f) ((dm/dc) • C f1) ((dm/dc)^2 • C f2) := by
    simpa only [C,f,f1,f2,two_smul,two_nsmul] using HF
  have HR := mixed_reverse_cutoff_zero_trace_jet lc dc lm dm hc hm hsub HQ χ χ1 χ2
    hχ hχ1 χz χ1z χ2z
  have HR' : CellZeroTraceJet (cellMulC χ q)
      (cellMulC χ q1+cellMulC χ1 q)
      (cellMulC χ q2+2 • cellMulC χ1 q1+cellMulC χ2 q) := by
    dsimp only [q,q1,q2,R,C]
    convert HR using 1 <;> simp only [map_smul] <;> module
  rw [nested_forward_as_primal dc bc dbc kc hbc HP HR',
    nested_reverse_as_primal dm bm km HF' HQ]
  exact nested_transferred_primal_shell lc dc lm dm hc hm hsub χ χ1 χ2 bc bm kc km p p1 p2 Q Q1 Q2

theorem nested_mixed_actual_wall_shell (U DU : C(ℝ,ℝ))
    (hU : ∀ x, HasDerivAt U (DU x) x)
    (lc dc lm dm vc ec vm em : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm))
    (χ χ1 χ2 : C(ℝ,ℝ))
    (hχ : ∀ x, HasDerivAt χ (χ1 x) x) (hχ1 : ∀ x, HasDerivAt χ1 (χ2 x) x)
    (χz : MixedWallSupport lc dc lm dm χ)
    (χ1z : MixedWallSupport lc dc lm dm χ1)
    (χ2z : MixedWallSupport lc dc lm dm χ2)
    {p p1 p2 Q Q1 Q2 : CellL2}
    (HP : CellZeroTraceJet p p1 p2) (HQ : CellZeroTraceJet Q Q1 Q2) :
    let C := wallCoordinateTransfer lc dc lm dm
    let R := ContinuousLinearMap.adjoint C
    let q := R Q
    let q1 := (dc/dm) • R Q1
    let q2 := (dc/dm)^2 • R Q2
    let f := cellMulC χ p
    let f1 := cellMulC χ p1+cellMulC χ1 p
    let f2 := cellMulC χ p2+2 • cellMulC χ1 p1+cellMulC χ2 p
    nestedForwardForm dc (physicalWallDrift U lc dc vc ec)
      (physicalWallDriftD DU lc dc ec) (ec/(2*dc)) p p2
      (cellMulC χ q) (cellMulC χ q1+cellMulC χ1 q)
      (cellMulC χ q2+2 • cellMulC χ1 q1+cellMulC χ2 q)
    -nestedReverseForm dm (physicalWallDrift U lm dm vm em) (em/(2*dm))
      Q Q2 (C f) ((dm/dc) • C f1) ((dm/dc)^2 • C f2)
    +inner ℝ (C ((em/(2*dm)-ec/(2*dc)) • f+
        cellMulC (relativeWallVelocity lc dc lm dm vc ec vm em) f1)) Q
    = -dc⁻¹^4*inner ℝ p2 (2 • cellMulC χ1 q1+cellMulC χ2 q)
      +dc⁻¹^4*inner ℝ (2 • cellMulC χ1 p1+cellMulC χ2 p) q2
      +dc⁻¹^2*(inner ℝ p1 (cellMulC χ1 q)-inner ℝ (cellMulC χ1 p) q1)
      +∫ z in (0:ℝ)..1,((U (lc+dc*z)-vc-ec*z)/dc)*χ1 z*p z*q z := by
  intro C R q q1 q2 f f1 f2
  have H := nested_mixed_genuine_weak_shell lc dc lm dm hc hm hsub χ χ1 χ2
    (physicalWallDrift U lc dc vc ec) (physicalWallDriftD DU lc dc ec)
    (physicalWallDrift U lm dm vm em) (ec/(2*dc)) (em/(2*dm)) hχ hχ1 χz χ1z χ2z
    (physical_wall_drift_deriv U DU hU lc dc vc ec hc.ne') HP HQ
  dsimp only at H
  rw [nested_relative_velocity_coeff U lc dc lm dm vc ec vm em hc.ne' hm.ne'] at H
  rw [← nested_material_shell_integral U lc dc vc ec χ1 p q]
  simpa only [sub_eq_add_neg] using H

theorem actual_mixed_nested_chronological_shell
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec MU MQ : ℝ) (f g : CellL2)
    (W : ClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec MU f)
    (V : ReverseClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em MQ g)
    (hs : 0<s)
    (hpos : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (χ χ1 χ2 : C(ℝ,ℝ))
    (hχ : ∀ x,HasDerivAt χ (χ1 x) x) (hχ1 : ∀ x,HasDerivAt χ1 (χ2 x) x)
    (χz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) (dc t) (lm t) (dm t) χ)
    (χ1z : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) (dc t) (lm t) (dm t) χ1)
    (χ2z : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) (dc t) (lm t) (dm t) χ2) :
    let D := fixedNestedFamily lm lc dm dc hpos hsub
    let C : WallCutoffFamily T := fixedNestedCutoff χ χ1 χ2 hχ hχ1
    ∀ bc cc bm cm : C(TimeInterval T,CellCoeffs),
    (∀ t (y : Icc (0:ℝ) 1), bc t y= -(vc+ec*y.val-physicalKSHeightSlope φ hφ (s+t.val)
      (D.childLeft t+D.childWidth t*y.val))/D.childWidth t ∧
      cc t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (D.childLeft t+D.childWidth t*y.val)-ec/(2*D.childWidth t)) →
    (∀ t (y : Icc (0:ℝ) 1),bm t y=(vm+em*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
      (D.motherLeft (timeReverse T t)+D.motherWidth (timeReverse T t)*y.val))/D.motherWidth (timeReverse T t) ∧
      cm t y=em/(2*D.motherWidth (timeReverse T t))) →
    let F := globalOperatorForce (explicitCurvatureTimeGenerator D.childWidth D.child_pos bc cc) W.curvature
    let B := explicitCurvatureTimeGenerator (D.motherWidth.comp (timeReverse T))
      (fun t => D.mother_pos (timeReverse T t)) bm cm
    let G := timeReflection T.val (globalOperatorForce B V.ageCurvature)
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    let wall := fixedCutWallForce lm lc dm dc vm vc em ec χ χ1 χ2
      (fun r => W.path (θ r)) (fun r => cellVolterra (W.curvature r)) (fun r => W.curvature r)
    ∀ᵐ r ∂timeMeasure T,
      inner ℝ (F r) (nestedPairQ D C V r)-inner ℝ (G r) (nestedPairP D C W r)+
        inner ℝ (wall r) (V.physicalPath (θ r))=
          actualNestedShellDensity lm lc dm dc vm vc em ec MU MQ f g W V χ1 χ2 r := by
  intro D C bc cc bm cm hcf hcg F B G θ wall
  let Zm := timeReflection T.val (timeExtend V.ageCurvature)
  have HF := (forward_chronological_form φ hφ s D.childLeft D.childWidth D.child_pos vc ec MU f W bc cc hcf).2
  have HG := (reverse_chronological_form φ hφ s D.motherLeft D.motherWidth D.mother_pos vm em MQ g V bm cm hcg).2
  filter_upwards [HF,HG,clamped_curvature_zero_trace_jet W,chronological_reverse_jet V,
    time_extend_restrict W.curvature,nested_pair_p_ae D C W,nested_pair_q_ae D C V,
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))]
    with r hF hG HP HQ hZ hPa hQa hi
  have ht : (θ r).val=r := by
    dsimp only [θ]
    rw [projIcc_of_mem T.property (mem_Icc_of_Ioc hi)]
  have hc := (hpos r (mem_Icc_of_Ioc hi)).2
  have hm := (hpos r (mem_Icc_of_Ioc hi)).1
  have hn := hsub r (mem_Icc_of_Ioc hi)
  let A := wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r)
  let R := ContinuousLinearMap.adjoint A
  let p := W.path (θ r)
  let p1 := cellVolterra (W.curvature r)
  let p2 := W.curvature r
  let Q := V.physicalPath (θ r)
  let Q1 := cellVolterra (Zm r)
  let Q2 := Zm r
  let q := R Q
  let q1 := (dc r/dm r) • R Q1
  let q2 := (dc r/dm r)^2 • R Q2
  let f0 := cellMulC χ p
  let f1 := cellMulC χ p1+cellMulC χ1 p
  let f2 := cellMulC χ p2+(2:ℝ) • cellMulC χ1 p1+cellMulC χ2 p
  let q0 := cellMulC χ q
  let qt1 := cellMulC χ q1+cellMulC χ1 q
  let qt2 := cellMulC χ q2+(2:ℝ) • cellMulC χ1 q1+cellMulC χ2 q
  change CellZeroTraceJet p p1 p2 at HP
  change CellZeroTraceJet Q Q1 Q2 at HQ
  have HAf := wall_transfer_cutoff_jet (lc r) (dc r) (lm r) (dm r) hc hm hn HP χ χ1 χ2 hχ hχ1
  change CellZeroTraceJet (A f0) ((dm r/dc r) • A f1) ((dm r/dc r)^2 • A f2) at HAf
  have HRq : CellZeroTraceJet q0 qt1 qt2 := by
    have H := mixed_reverse_cutoff_zero_trace_jet (lc r) (dc r) (lm r) (dm r) hc hm hn HQ χ χ1 χ2 hχ hχ1 (χz r (mem_Icc_of_Ioc hi)) (χ1z r (mem_Icc_of_Ioc hi)) (χ2z r (mem_Icc_of_Ioc hi))
    dsimp only [q0,qt1,qt2,q,q1,q2,R,A]
    convert H using 1 <;> simp only [map_smul] <;> module
  have hP : nestedPairP D C W r=(dm r/dc r)^2 • A f2 := by
    rw [hPa]
    change (dm (θ r).val/dc (θ r).val)^2 •
      wallCoordinateTransfer (lc (θ r).val) (dc (θ r).val) (lm (θ r).val) (dm (θ r).val) f2=_
    rw [ht]
  have hQ : nestedPairQ D C V r=qt2 := by
    rw [hQa]
    change cellMulC χ2 (ContinuousLinearMap.adjoint
        (wallCoordinateTransfer (lc (θ r).val) (dc (θ r).val) (lm (θ r).val) (dm (θ r).val)) Q)+
      (2*(dc (θ r).val/dm (θ r).val)) • cellMulC χ1 (ContinuousLinearMap.adjoint
        (wallCoordinateTransfer (lc (θ r).val) (dc (θ r).val) (lm (θ r).val) (dm (θ r).val)) Q1)+
      (dc (θ r).val/dm (θ r).val)^2 • cellMulC χ (ContinuousLinearMap.adjoint
        (wallCoordinateTransfer (lc (θ r).val) (dc (θ r).val) (lm (θ r).val) (dm (θ r).val)) Q2)=_
    rw [ht]
    dsimp only [qt2,q,q1,q2,R,A]
    simp only [map_smul]
    module
  have hreg := physicalKSHeightSlope_space_contDiff_four φ hφ
    (add_pos_of_pos_of_nonneg hs (θ r).property.1)
  let U : C(ℝ,ℝ) := ⟨physicalKSHeightSlope φ hφ (s+(θ r).val),hreg.continuous⟩
  let DU : C(ℝ,ℝ) := ⟨deriv (physicalKSHeightSlope φ hφ (s+(θ r).val)),hreg.continuous_deriv (by decide)⟩
  let cb := physicalWallDrift U (lc r) (dc r) vc ec
  let cdb := physicalWallDriftD DU (lc r) (dc r) ec
  let mb := physicalWallDrift U (lm r) (dm r) vm em
  have Hbc : bc (θ r)=⟨fun y => (-cb) y.val,(-cb).continuous.comp continuous_subtype_val⟩ := by
    ext y
    have H := (hcf (θ r) y).1
    change bc (θ r) y= -(vc+ec*y.val-U (lc (θ r).val+dc (θ r).val*y.val))/dc (θ r).val at H
    rw [ht] at H
    exact H.trans (actual_wall_forward_coeff_values U DU (lc r) (dc r) vc ec y.val).1.symm
  have Hcc : cc (θ r)=⟨fun y => (ContinuousMap.const ℝ (ec/(2*dc r))-cdb) y.val,
      (ContinuousMap.const ℝ (ec/(2*dc r))-cdb).continuous.comp continuous_subtype_val⟩ := by
    ext y
    have H := (hcf (θ r) y).2
    change cc (θ r) y=DU (lc (θ r).val+dc (θ r).val*y.val)-ec/(2*dc (θ r).val) at H
    rw [ht] at H
    exact H.trans (actual_wall_forward_coeff_values U DU (lc r) (dc r) vc ec y.val).2.symm
  have Hbm : bm (timeReverse T (θ r))=⟨fun y => mb y.val,mb.continuous.comp continuous_subtype_val⟩ := by
    ext y
    have H := (hcg (timeReverse T (θ r)) y).1
    rw [reverse_time_twice (θ r)] at H
    change bm (timeReverse T (θ r)) y=(vm+em*y.val-U (lm (θ r).val+dm (θ r).val*y.val))/dm (θ r).val at H
    rw [ht] at H
    exact H
  have Hcm : cm (timeReverse T (θ r))=⟨fun _ => em/(2*dm r),continuous_const⟩ := by
    ext y
    have H := (hcg (timeReverse T (θ r)) y).2
    rw [reverse_time_twice (θ r)] at H
    change cm (timeReverse T (θ r)) y=em/(2*dm (θ r).val) at H
    rw [ht] at H
    exact H
  have hf := hF _ _ _ HRq
  have hg := hG _ _ _ HAf
  rw [hZ,Hbc,Hcc] at hf
  rw [Hbm,Hcm] at hg
  change inner ℝ (F r) qt2= -(dc (θ r).val)⁻¹^4*inner ℝ p2 qt2+
    inner ℝ p ((-(dc (θ r).val)⁻¹^2) • qt2+cellMulC (-cb) qt1+
      cellMulC (ContinuousMap.const ℝ (ec/(2*dc r))-cdb) q0) at hf
  rw [ht] at hf
  change inner ℝ (G r) ((dm r/dc r)^2 • A f2)= -(dm (θ r).val)⁻¹^4*inner ℝ Q2 ((dm r/dc r)^2 • A f2)+
    inner ℝ Q ((-(dm (θ r).val)⁻¹^2) • ((dm r/dc r)^2 • A f2)+
      cellMulC mb ((dm r/dc r) • A f1)+cellMulC (ContinuousMap.const ℝ (em/(2*dm r))) (A f0)) at hg
  rw [ht,mulC_const] at hg
  have hw := fixed_cut_wall_force_coordinate lm lc dm dc r vm vc em ec hc hm hn χ χ1 χ2 hχ hχ1
    (fun r => W.path (θ r)) (fun r => cellVolterra (W.curvature r)) (fun r => W.curvature r) HP
  change wall r=A ((em/(2*dm r)-ec/(2*dc r)) • f0+
    cellMulC (relativeWallVelocity (lc r) (dc r) (lm r) (dm r) vc ec vm em) f1) at hw
  rw [hP,hQ,hf,hg,hw]
  have H := nested_mixed_actual_wall_shell U DU
    (fun x => (hreg.differentiable (by decide) x).hasDerivAt)
    (lc r) (dc r) (lm r) (dm r) vc ec vm em hc hm hn χ χ1 χ2 hχ hχ1 (χz r (mem_Icc_of_Ioc hi)) (χ1z r (mem_Icc_of_Ioc hi)) (χ2z r (mem_Icc_of_Ioc hi)) HP HQ
  simpa only [nestedForwardForm,nestedReverseForm,actualNestedShellDensity,
    A,R,p,p1,p2,Q,Q1,Q2,q,q1,q2,f0,f1,f2,q0,qt1,qt2,cb,cdb,mb,U,DU,Zm,θ,
    two_smul,two_nsmul,ContinuousMap.coe_mk] using H

end KS.Stability