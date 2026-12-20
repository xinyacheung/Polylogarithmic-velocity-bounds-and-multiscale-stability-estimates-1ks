import KS.Stability.Estimates.NestedGenuineWeakShell

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

noncomputable def physicalWallDrift (U : C(ℝ,ℝ)) (l d v e : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => (v+e*y-U (l+d*y))/d,
    ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (U.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).div_const d⟩

noncomputable def physicalWallDriftD (DU : C(ℝ,ℝ)) (l d e : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => e/d-DU (l+d*y),continuous_const.sub
    (DU.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))⟩

noncomputable def relativeWallVelocity (lc dc lm dm vc ec vm em : ℝ) : C(ℝ,ℝ) :=
  ⟨fun z => (vm+em*((lc+dc*z-lm)/dm)-vc-ec*z)/dc,by fun_prop⟩

theorem actual_wall_forward_coeff_values (U DU : C(ℝ,ℝ))
    (l d v e y : ℝ) :
    (-physicalWallDrift U l d v e) y= -(v+e*y-U (l+d*y))/d ∧
    (ContinuousMap.const ℝ (e/(2*d))-physicalWallDriftD DU l d e) y=
      DU (l+d*y)-e/(2*d) := by
  constructor
  · change -((v+e*y-U (l+d*y))/d)= -(v+e*y-U (l+d*y))/d
    ring
  · change e/(2*d)-(e/d-DU (l+d*y))=DU (l+d*y)-e/(2*d)
    ring

theorem physical_wall_drift_deriv (U DU : C(ℝ,ℝ))
    (hU : ∀ x, HasDerivAt U (DU x) x) (l d v e : ℝ) (hd : d≠0) :
    ∀ x, HasDerivAt (physicalWallDrift U l d v e) (physicalWallDriftD DU l d e x) x := by
  intro x
  have hlin : HasDerivAt (fun y : ℝ => l+d*y) d x := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id x).const_mul d).const_add l
  have hu := (hU (l+d*x)).comp x hlin
  have hb := ((((hasDerivAt_id x).const_mul e).const_add v).sub hu).div_const d
  change HasDerivAt (fun y => (v+e*y-U (l+d*y))/d) (e/d-DU (l+d*x)) x
  convert hb using 1 <;> simp only [id_eq,mul_one,Pi.sub_apply,Function.comp_apply]
  field_simp [hd]

/-- U cancels at the SAME physical point in the relative wall velocity.
It is not a free correction that can be chosen to cancel the drift. -/
theorem nested_relative_velocity_coeff (U : C(ℝ,ℝ))
    (lc dc lm dm vc ec vm em : ℝ) (hc : dc≠0) (hm : dm≠0) :
    (dm/dc) • wallPullbackCoeff lc dc lm dm (physicalWallDrift U lm dm vm em)
      -physicalWallDrift U lc dc vc ec = relativeWallVelocity lc dc lm dm vc ec vm em := by
  ext z
  change (dm/dc)*((vm+em*((lc+dc*z-lm)/dm)-U (lm+dm*((lc+dc*z-lm)/dm)))/dm)
      -(vc+ec*z-U (lc+dc*z))/dc = (vm+em*((lc+dc*z-lm)/dm)-vc-ec*z)/dc
  have hx : lm+dm*((lc+dc*z-lm)/dm)=lc+dc*z := by field_simp [hm]; ring
  rw [hx]
  field_simp [hc,hm]; ring

/-- On genuine differentiable fixed child profiles, the correction in the
weak identity is exactly the derivative of the half-density transfer at
fixed mother coordinate. No freely specified correction is introduced. -/
theorem nested_relative_cutoff_derivative
    (lm lc dm dc : ℝ → ℝ) (t y vm vc em ec : ℝ)
    (hlm : HasDerivAt lm vm t) (hlc : HasDerivAt lc vc t)
    (hdm : HasDerivAt dm em t) (hdc : HasDerivAt dc ec t)
    (hm : 0<dm t) (hc : 0<dc t)
    (χ χ1 g g1 : C(ℝ,ℝ))
    (hχ : ∀ x, HasDerivAt χ (χ1 x) x) (hg : ∀ x, HasDerivAt g (g1 x) x) :
    let z := (lm t+dm t*y-lc t)/dc t
    let η := Real.sqrt (dm t)/Real.sqrt (dc t)
    HasDerivAt (fun r => (Real.sqrt (dm r)/Real.sqrt (dc r))*
      (χ ((lm r+dm r*y-lc r)/dc r)*g ((lm r+dm r*y-lc r)/dc r)))
      (η*((em/(2*dm t)-ec/(2*dc t))*(χ z*g z)+
        relativeWallVelocity (lc t) (dc t) (lm t) (dm t) vc ec vm em z*
          (χ1 z*g z+χ z*g1 z))) t := by
  intro z η
  have hp := (hχ z).mul (hg z)
  change HasDerivAt (fun x => χ x*g x) (χ1 z*g z+χ z*g1 z) z at hp
  have H := relative_wall_derivative lm lc dm dc (fun x => χ x*g x)
    t y vm vc em ec hlm hlc hdm hdc hm hc hp.differentiableAt
  change HasDerivAt _ (η*((em/(2*dm t)-ec/(2*dc t))*(χ z*g z)+
    ((vm+em*y-vc-ec*z)/dc t)*deriv (fun x => χ x*g x) z)) t at H
  rw [hp.deriv] at H
  have hy : (lc t+dc t*z-lm t)/dm t=y := by
    dsimp only [z]
    field_simp [hc.ne',hm.ne']; ring
  change HasDerivAt _ (η*((em/(2*dm t)-ec/(2*dc t))*(χ z*g z)+
    ((vm+em*((lc t+dc t*z-lm t)/dm t)-vc-ec*z)/dc t)*(χ1 z*g z+χ z*g1 z))) t
  rw [hy]
  exact H

/-- The final drift shell is the physical material cutoff drift, with its
sign verified against the original child wall velocity. -/
theorem nested_material_shell_integral (U : C(ℝ,ℝ)) (lc dc vc ec : ℝ)
    (χ1 : C(ℝ,ℝ)) (p q : CellL2) :
    -inner ℝ (cellMulC (physicalWallDrift U lc dc vc ec) (cellMulC χ1 p)) q =
      ∫ z in (0:ℝ)..1,((U (lc+dc*z)-vc-ec*z)/dc)*χ1 z*p z*q z := by
  rw [← inner_neg_left,← mulC_neg]
  have H := cell_inner_from_reps
    (cell_mulC_ae (-physicalWallDrift U lc dc vc ec) (cellMulC χ1 p)).symm
    (EventuallyEq.rfl (f := (q : ℝ → ℝ)))
  rw [H]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  apply integral_congr_ae
  filter_upwards [cell_mulC_ae χ1 p] with z hz
  simp only [hz,ContinuousMap.neg_apply]
  change (-((vc+ec*z-U (lc+dc*z))/dc))*(χ1 z*p z)*q z = _
  ring

/-- Actual two-wall physical identity at a fixed positive time, for ANY
genuine two clamped H² jets. The physical slope U and its derivative DU are
shared by the two walls. The five surviving slots are all χ' or χ'' slots. -/
theorem nested_actual_wall_shell (U DU : C(ℝ,ℝ))
    (hU : ∀ x, HasDerivAt U (DU x) x)
    (lc dc lm dm vc ec vm em : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm))
    (χ χ1 χ2 : C(ℝ,ℝ))
    (hχ : ∀ x, HasDerivAt χ (χ1 x) x) (hχ1 : ∀ x, HasDerivAt χ1 (χ2 x) x)
    (χz : ∀ x, x ∉ Ioo (0:ℝ) 1 → χ x=0)
    (χ1z : ∀ x, x ∉ Ioo (0:ℝ) 1 → χ1 x=0)
    (χ2z : ∀ x, x ∉ Ioo (0:ℝ) 1 → χ2 x=0)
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
  have H := nested_genuine_weak_shell lc dc lm dm hc hm hsub χ χ1 χ2
    (physicalWallDrift U lc dc vc ec) (physicalWallDriftD DU lc dc ec)
    (physicalWallDrift U lm dm vm em) (ec/(2*dc)) (em/(2*dm)) hχ hχ1 χz χ1z χ2z
    (physical_wall_drift_deriv U DU hU lc dc vc ec hc.ne') HP HQ
  dsimp only at H
  rw [nested_relative_velocity_coeff U lc dc lm dm vc ec vm em hc.ne' hm.ne'] at H
  rw [← nested_material_shell_integral U lc dc vc ec χ1 p q]
  simpa only [sub_eq_add_neg] using H

end KS.Stability
