import KS.Stability.Estimates.MixedPhysicalShellSlab
import KS.Stability.Estimates.MixedPhysicalShellEndpoints
import KS.Stability.Estimates.ClosedPairPrimitive
import KS.Stability.PhysicalSpace.MixedSlabLaw
import KS.Stability.Clamped.ReverseWallActualDensity
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 650000 in
theorem mixed_physical_shell_closed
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
    (hddz : ∀ t ∈ Icc 0 T.val,MixedWallSupport (lc t) (dc t) (lm t) (dm t) ddq) (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤T.val) :
    let D := fixedNestedFamily lm lc dm dc hpos hsub
    let θ := projIcc 0 T.val T.property
    inner ℝ (D.forward (θ b) (cellMulC q (W.path (θ b)))) (V.physicalPath (θ b))-
      inner ℝ (D.forward (θ a) (cellMulC q (W.path (θ a)))) (V.physicalPath (θ a))=
      ∫ r in a..b,actualNestedShellDensity lm lc dm dc vm vc em ec MU MQ f g W V dq ddq r := by
  intro D θ
  let E := fun r => inner ℝ (D.forward (θ r) (cellMulC q (W.path (θ r)))) (V.physicalPath (θ r))
  let S := actualNestedShellDensity lm lc dm dc vm vc em ec MU MQ f g W V dq ddq
  obtain ⟨iS,_⟩ := mixed_physical_shell_endpoints lm lc dm dc vm vc em ec MU MQ f g W V hs hpos hsub hw
    q dq ddq hq hdq hz hdz hddz
  have hi : IntervalIntegrable S volume 0 T.val :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr iS
  rcases T.property.eq_or_lt with hT|hT
  · have hb0 : b=0 := by linarith
    have ha0 : a=0 := by linarith
    subst a; subst b
    simp only [sub_self,intervalIntegral.integral_same]
  obtain ⟨_,_,hr,ht⟩ := physical_nested_pair_traces D (cellMulC q) φ hφ s hs
    vc ec MU vm em MQ f g W V
  have prim := closed_pair_primitive T.property E S (hr 0 le_rfl hT) ht hi (fun a b ha hab hb =>
    mixed_physical_shell_slab lm lc dm dc vm vc em ec MU MQ f g W V hs hpos hsub hw
      q dq ddq hq hdq hz hdz hddz a b ha hab hb)
  have ia : IntervalIntegrable S volume 0 a :=
    hi.mono_set (by rw [uIcc_of_le ha,uIcc_of_le T.property]; exact Icc_subset_Icc_right (hab.trans hb))
  have ib : IntervalIntegrable S volume 0 b :=
    hi.mono_set (by rw [uIcc_of_le (ha.trans hab),uIcc_of_le T.property]; exact Icc_subset_Icc_right hb)
  have H := congrArg₂ (·-·) (prim b ⟨ha.trans hab,hb⟩) (prim a ⟨ha,hab.trans hb⟩)
  rw [intervalIntegral.integral_interval_sub_left ib ia] at H
  change E b-E a=_
  linarith


end KS.Stability
