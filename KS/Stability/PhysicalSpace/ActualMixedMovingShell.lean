import KS.Stability.PhysicalSpace.ActualNestedDualRowIdentity
import KS.Stability.Estimates.MixedPhysicalShellClosed
import KS.Stability.Estimates.SmoothSpaceTimeTest
import KS.Stability.Estimates.ObservationShellJetUpper
import KS.Stability.PhysicalSpace.MixedSlabLaw
import KS.Stability.Clamped.ReverseWallActualDensity
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 300000 in
theorem actual_mixed_moving_shell
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec MU MQ : ℝ) (f g : CellL2)
    (W : ClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec MU f)
    (V : ReverseClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em MQ g)
    (hs : 0<s)
    (hpos : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo 0 T.val,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)

    (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤T.val)
    (j dj : ℝ → Fin 3 → C(ℝ,ℝ))
    (hdj : ∀ i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => dj z.1 i z.2.val))
    (htime : ∀ t y i,HasDerivAt (fun r => j r i y) (dj t i y) t)
    (hjet : ∀ t∈Icc a b,∀ z∈({j t,dj t} : Set (Fin 3 → C(ℝ,ℝ))),
      (∀ y,HasDerivAt (z 0) (z 1 y) y) ∧ (∀ y,HasDerivAt (z 1) (z 2 y) y))
    (hsupport : ∀ t∈Icc a b,∀ z∈({j t,dj t} : Set (Fin 3 → C(ℝ,ℝ))),
      ∀ r∈Icc 0 T.val,∀ i,MixedWallSupport (lc r) (dc r) (lm r) (dm r) (z i)) :
    let D := fixedNestedFamily lm lc dm dc hpos hsub
    let θ := projIcc 0 T.val T.property
    let density := fun r => observationShellDensity lm lc dm dc vm vc em ec MU MQ f g W V
      (j r 1) (j r 2) (dj r 0) r
    IntervalIntegrable density volume a b ∧
    inner ℝ (D.forward (θ b) (cellMulC (j b 0) (W.path (θ b)))) (V.physicalPath (θ b))-
      inner ℝ (D.forward (θ a) (cellMulC (j a 0) (W.path (θ a)))) (V.physicalPath (θ a))=
      ∫ r in a..b,density r := by
  intro D θ density
  obtain ⟨bc,cc,Hc⟩ := clamped_lower_coefficients (T := T) φ hφ s hs D.childLeft D.childWidth D.child_pos vc ec
  have hbc : ∀ t (y : Icc (0:ℝ) 1), bc t y= -(vc+ec*y.val-physicalKSHeightSlope φ hφ (s+t.val)
      (lc t.val+dc t.val*y.val))/dc t.val := fun t y => (Hc t y).1
  let P := actualNestedDualProfiles D W V bc
  let E := P.energyRow
  let F := P.shellRow D
  let q := fun t => restrictTriple (j t)
  let dq := fun t => restrictTriple (dj t)
  obtain ⟨hdq,hq⟩ := smooth_spacetime_test_compact j dj hdj htime
  have slots (z : Fin 3 → C(ℝ,ℝ)) :
      restrictTriple z=spatialTestRestrict (z 0) (z 1) (z 2) := by
    funext i; fin_cases i <;> rfl
  have energy (z : Fin 3 → C(ℝ,ℝ)) (r : ℝ) :
      E r (restrictTriple z)=
        inner ℝ (D.forward (θ r) (cellMulC (z 0) (W.path (θ r)))) (V.physicalPath (θ r)) := by
    rw [slots]
    exact actual_nested_energy_row_apply D W V bc (z 0) (z 1) (z 2) r
  have iab : Ioc a b⊆Ioc (0:ℝ) T.val := fun _ h => ⟨ha.trans_lt h.1,h.2.trans hb⟩
  obtain ⟨iE,iF⟩ := P.rows_integrable D
  have iEa : DualIntegrable E (volume.restrict (Ioc a b)) :=
    iE.mono_measure (Measure.restrict_mono_set (μ := volume) iab)
  have iFa : DualIntegrable F (volume.restrict (Ioc a b)) :=
    iF.mono_measure (Measure.restrict_mono_set (μ := volume) iab)
  have fixed (t : ℝ) (ht : t∈Icc a b) (z : Fin 3 → C(ℝ,ℝ))
      (hz : z∈({j t,dj t} : Set (Fin 3 → C(ℝ,ℝ))))
      (r : ℝ) (hr : r∈Icc a b) :
      E r (restrictTriple z)-E a (restrictTriple z)=
        ∫ u in a..r,F u (restrictTriple z) := by
    obtain ⟨hz1,hz2⟩ := hjet t ht z hz
    have H := mixed_physical_shell_closed lm lc dm dc vm vc em ec MU MQ f g W V hs hpos hsub hw
      (z 0) (z 1) (z 2) hz1 hz2
      (fun u hu => hsupport t ht z hz u hu 0)
      (fun u hu => hsupport t ht z hz u hu 1)
      (fun u hu => hsupport t ht z hz u hu 2) a r ha hr.1 (hr.2.trans hb)
    rw [energy z r,energy z a]
    refine H.trans ?_
    rw [intervalIntegral.integral_of_le hr.1,intervalIntegral.integral_of_le hr.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := r))] with u hu
    rw [slots]
    exact (actual_nested_shell_row_apply lm lc dm dc vm vc em ec MU MQ f g W V hs hpos hsub
      bc hbc (z 0) (z 1) (z 2) u ⟨ha.trans hu.1.le,hu.2.trans (hr.2.trans hb)⟩).symm
  have H := moving_dual_test a b hab E F iEa iFa q dq hq hdq (by
    intro t ht r hr c hc
    rcases hc with h | h
    · subst c; exact fixed t ht (j t) (by simp) r hr
    · have h' : c=dq t := h
      subst c; exact fixed t ht (dj t) (by simp) r hr)
  have eq (r : ℝ) (hr : r∈Icc a b) : F r (q r)+E r (dq r)=density r := by
    dsimp only [q,dq]
    rw [slots,slots]
    rw [actual_nested_shell_row_apply lm lc dm dc vm vc em ec MU MQ f g W V hs hpos hsub
      bc hbc (j r 0) (j r 1) (j r 2) r ⟨ha.trans hr.1,hr.2.trans hb⟩]
    change _+inner ℝ (D.reverse (θ r) (V.physicalPath (θ r)))
      (cellMulC (dj r 0) (W.path (θ r)))=density r
    rw [real_inner_comm]
    have ht : (θ r).val=r := by
      exact congrArg Subtype.val (projIcc_of_mem T.property ⟨ha.trans hr.1,hr.2.trans hb⟩)
    simp only [density,observationShellDensity,D,fixedNestedFamily,
      NestedWallFamily.reverse,NestedWallFamily.forward,wallTimeCoeffs,ContinuousMap.coe_mk,ht,θ]
  have hqcont : Continuous q := continuous_iff_continuousAt.mpr (fun r => (hq r).continuousAt)
  have ii := (integrable_dual_test hab F iFa q hqcont).add
    (integrable_dual_test hab E iEa dq hdq)
  have ie : (fun r => F r (q r)+E r (dq r))=ᵐ[volume.restrict (Ioc a b)] density := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr
    exact eq r (mem_Icc_of_Ioc hr)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp ii).congr ie),?_⟩
  dsimp only [q] at H
  rw [energy (j b) b,energy (j a) a] at H
  refine H.trans ?_
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  exact integral_congr_ae ie


end KS.Stability

