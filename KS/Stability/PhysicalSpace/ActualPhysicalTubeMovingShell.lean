import KS.Stability.PhysicalSpace.ActualMixedMovingShell
import KS.Stability.PhysicalSpace.TubeFrozenSupport
import KS.Stability.Estimates.MixedPhysicalShellClosed
import KS.Stability.Estimates.SmoothSpaceTimeTest
import KS.Stability.Estimates.ObservationShellJetUpper
import KS.Stability.PhysicalSpace.MixedSlabLaw
import KS.Stability.Clamped.ReverseWallActualDensity
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 900000 in
theorem actual_physical_tube_moving_shell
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

    (ψ : Fin 4 → C(ℝ,ℝ))
    (hψ : ∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x)
    (hψz : ∀ i z,2 < |z| → ψ i z=0)
    (l d o u w : ℝ) (hwpos : 0<w)
    (hchart : ∀ r∈Icc 0 T.val,lc r=l+vc*r ∧ dc r=d+ec*r)
    (hleft : (∀ r∈Icc 0 T.val,lc r=lm r) ∨ ∀ t∈Icc a b,l+vc*t≤o+u*t-3*w)
    (hright : (∀ r∈Icc 0 T.val,lc r+dc r=lm r+dm r) ∨
      ∀ t∈Icc a b,o+u*t+3*w≤l+vc*t+(d+ec*t)) :
    let D := fixedNestedFamily lm lc dm dc hpos hsub
    let θ := projIcc 0 T.val T.property
    let j := tubeCutJetFamily ψ l d vc ec o u w
    let dj := tubeCutTimeJetFamily ψ l d vc ec o u w
    let density := fun r => observationShellDensity lm lc dm dc vm vc em ec MU MQ f g W V
      (j r 1) (j r 2) (dj r 0) r
    IntervalIntegrable density volume a b ∧
    inner ℝ (D.forward (θ b) (cellMulC (j b 0) (W.path (θ b)))) (V.physicalPath (θ b))-
      inner ℝ (D.forward (θ a) (cellMulC (j a 0) (W.path (θ a)))) (V.physicalPath (θ a))=
      ∫ r in a..b,density r := by
  intro D θ j dj density
  obtain ⟨hdj,htime⟩ := physical_tube_time_jet ψ hψ l d vc ec o u w
  apply actual_mixed_moving_shell lm lc dm dc vm vc em ec MU MQ f g W V hs hpos hsub hw
    a b ha hab hb j dj hdj htime
  · intro t ht
    exact physical_tube_frozen_jet ψ hψ l d vc ec o u w t
  · intro t ht z hz r hr i
    have htT : t∈Icc 0 T.val := ⟨ha.trans ht.1,ht.2.trans hb⟩
    have hdt : 0<d+ec*t := by rw [← (hchart t htT).2]; exact (hpos t htT).2
    have hl : lc r=lm r ∨ l+vc*t≤o+u*t-3*w :=
      hleft.elim (fun h => Or.inl (h r hr)) (fun h => Or.inr (h t ht))
    have hh : lc r+dc r=lm r+dm r ∨ o+u*t+3*w≤l+vc*t+(d+ec*t) :=
      hright.elim (fun h => Or.inl (h r hr)) (fun h => Or.inr (h t ht))
    exact physical_tube_frozen_support ψ hψz l d vc ec o u w t (lc r) (dc r) (lm r) (dm r)
      hwpos hdt (hpos r hr).2 hl hh z hz i


end KS.Stability
