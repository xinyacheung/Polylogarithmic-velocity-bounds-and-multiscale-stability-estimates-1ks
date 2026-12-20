import KS.Stability.Estimates.MixedWallReverseJet
import KS.Stability.FiniteIntervals.AffineWallCover
import KS.Stability.Clamped.PiecewiseWallFlow

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Restriction of one physical tube profile to the actual clipped child.
The center and physical scale belong to the new tube, not to an inherited wall. -/
noncomputable def tubeProfilePullback (ψ : C(ℝ,ℝ)) (lc dc center w : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => ψ ((lc+dc*y-center)/w),ψ.continuous.comp
    (((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const).div_const w)⟩

theorem MixedWallSupport.smul {lc dc lm dm : ℝ} {f : C(ℝ,ℝ)}
    (h : MixedWallSupport lc dc lm dm f) (a : ℝ) :
    MixedWallSupport lc dc lm dm (a • f) := by
  intro x hx hn
  simp only [ContinuousMap.smul_apply,smul_eq_mul,h x hx hn,mul_zero]

theorem clipped_tube_nested (lm rm nl nr : ℝ) :
    Ioc (max lm nl) (max lm nl+(min rm nr-max lm nl)) ⊆ Ioc lm rm := by
  intro x hx
  refine ⟨lt_of_le_of_lt (le_max_left lm nl) hx.1,?_⟩
  have hr : x≤min rm nr := by linarith only [hx.2]
  exact hr.trans (min_le_left rm nr)

/-- On inherited sides there is no cutoff requirement. Only the part of
the mother excluded by the NEW tube must vanish. -/
theorem clipped_tube_mixed_support (lm rm nl nr center w : ℝ)
    (hc : 0<min rm nr-max lm nl) (ψ : C(ℝ,ℝ))
    (hψ : ∀ x,x∉Ioc nl nr → ψ ((x-center)/w)=0) :
    MixedWallSupport (max lm nl) (min rm nr-max lm nl) lm (rm-lm)
      (tubeProfilePullback ψ (max lm nl) (min rm nr-max lm nl) center w) := by
  intro x hm hn
  have hnew : x∉Ioc nl nr := by
    intro hx
    apply hn
    constructor
    · exact max_lt hm.1 hx.1
    · have hmr : x≤rm := by linarith only [hm.2]
      have hmin := le_min hmr hx.2
      linarith only [hmin]
  change ψ ((max lm nl+(min rm nr-max lm nl)*((x-max lm nl)/(min rm nr-max lm nl))-center)/w)=0
  have hid : max lm nl+(min rm nr-max lm nl)*((x-max lm nl)/(min rm nr-max lm nl))=x := by
    field_simp [hc.ne']
    ring
  rw [hid]
  exact hψ x hnew

/-- An explicit fixed physical shell: a profile vanishing for |z|>2 is
supported in every tube containing [center-3w,center+3w]. The extra margin
also handles the excluded left endpoint of Ioc without a trace convention. -/
theorem clipped_tube_shell_support (lm rm nl nr center w : ℝ)
    (hc : 0<min rm nr-max lm nl) (hw : 0<w)
    (hl : nl≤center-3*w) (hr : center+3*w≤nr)
    (ψ : C(ℝ,ℝ)) (hψ : ∀ z,2 < |z| → ψ z=0) :
    MixedWallSupport (max lm nl) (min rm nr-max lm nl) lm (rm-lm)
      (tubeProfilePullback ψ (max lm nl) (min rm nr-max lm nl) center w) := by
  apply clipped_tube_mixed_support lm rm nl nr center w hc ψ
  intro x hx
  apply hψ
  by_cases hxl : x≤nl
  · have hh : (x-center)/w < -2 := (div_lt_iff₀ hw).mpr (by linarith)
    exact lt_of_lt_of_le (by linarith : 2< -((x-center)/w)) (neg_le_abs _)
  · have hxr : nr<x := lt_of_not_ge (fun hh => hx ⟨lt_of_not_ge hxl,hh⟩)
    have hh : 2<(x-center)/w := (lt_div_iff₀ hw).mpr (by linarith)
    exact hh.trans_le (le_abs_self _)

/-- Real reverse-test qualification after clipping by either mother wall.
The only derivative inputs are the actual pulled-back jets; all three
mixed-support inputs and the nesting are proved here. -/
theorem clipped_tube_reverse_jet (lm rm nl nr center w : ℝ)
    (hm : 0<rm-lm) (hc : 0<min rm nr-max lm nl) (hw : 0<w)
    (hl : nl≤center-3*w) (hr : center+3*w≤nr)
    (ψ ψ1 ψ2 : C(ℝ,ℝ))
    (hψ : ∀ z,2 < |z| → ψ z=0) (hψ1 : ∀ z,2 < |z| → ψ1 z=0)
    (hψ2 : ∀ z,2 < |z| → ψ2 z=0) :
    let lc := max lm nl
    let dc := min rm nr-lc
    let q := tubeProfilePullback ψ lc dc center w
    let q1 := (dc/w) • tubeProfilePullback ψ1 lc dc center w
    let q2 := (dc/w)^2 • tubeProfilePullback ψ2 lc dc center w
    (∀ y,HasDerivAt q (q1 y) y) → (∀ y,HasDerivAt q1 (q2 y) y) →
    ∀ Q Q1 Q2 : CellL2,CellZeroTraceJet Q Q1 Q2 →
    let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm (rm-lm))
    CellZeroTraceJet (cellMulC q (R Q))
      (cellMulC q1 (R Q)+(dc/(rm-lm)) • cellMulC q (R Q1))
      (cellMulC q2 (R Q)+(2*(dc/(rm-lm))) • cellMulC q1 (R Q1)+
        (dc/(rm-lm))^2 • cellMulC q (R Q2)) := by
  intro lc dc q q1 q2 hq hq1 Q Q1 Q2 HQ R
  have hn : Ioc lc (lc+dc) ⊆ Ioc lm (lm+(rm-lm)) := by
    simpa [lc,dc] using clipped_tube_nested lm rm nl nr
  exact mixed_reverse_cutoff_zero_trace_jet lc dc lm (rm-lm) hc hm hn HQ q q1 q2 hq hq1
    (clipped_tube_shell_support lm rm nl nr center w hc hw hl hr ψ hψ)
    ((clipped_tube_shell_support lm rm nl nr center w hc hw hl hr ψ1 hψ1).smul (dc/w))
    ((clipped_tube_shell_support lm rm nl nr center w hc hw hl hr ψ2 hψ2).smul ((dc/w)^2))

/-- Actual max/min geometry has a finite affine cover, including ties and
zero-duration leaves. No nondegeneracy of the crossing angle is required. -/
theorem two_tube_clipped_cover (a b lm vm rm wm nl vn nr wn : ℝ) (hab : a≤b) :
    WallCover (fun t => max (lm+vm*t) (nl+vn*t))
      (fun t => min (rm+wm*t) (nr+wn*t)) a b := by
  exact insert_right_wall
    (insert_left_wall (.leaf hab lm vm rm wm (fun _ _ => rfl) (fun _ _ => rfl)) nl vn) nr wn

end KS.Stability
