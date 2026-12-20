import KS.Stability.Estimates.ZeroTracePhysicalBilinear
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Weak first-order integration by parts against another genuine H² jet.
The original rough jet is retained; Green tests are used only by density. -/
theorem zero_derivative_jet_pair {p dp q dq h : CellL2}
    (HP : CellZeroTraceDerivative p dp) (HQ : CellZeroTraceJet q dq h) :
    inner ℝ p dq = -inner ℝ dp q := by
  have HG (f : CellL2) :
      inner ℝ p (cellResolventD f) = -inner ℝ dp (cellResolvent f) := by
    apply cell_restrict_dense.induction_on
      (p := fun f => inner ℝ p (cellResolventD f) = -inner ℝ dp (cellResolvent f)) f
      (isClosed_eq (by fun_prop) (by fun_prop))
    intro a
    rw [resolvent_on_continuous,resolvent_on_continuous]
    apply HP (greenJetC 0 (by decide) a) (greenJetC 1 (by decide) a)
    intro x
    change HasDerivAt (iteratedDeriv 0 (cellGreen a)) (iteratedDeriv 1 (cellGreen a) x) x
    simpa only [iteratedDeriv_zero,iteratedDeriv_one] using
      ((clamped_green_inverse a.continuous).1.differentiable (by decide) x).hasDerivAt
  have hh := zero_jet_curvature_mem HQ
  change h ∈ closure (range fun f => cellResolventD2 f) at hh
  have HE : inner ℝ p (cellVolterra h) =
      -inner ℝ dp (cellVolterra (cellVolterra h)) := by
    refine closure_minimal (t := {z : CellL2 |
      inner ℝ p (cellVolterra z) = -inner ℝ dp (cellVolterra (cellVolterra z))})
      ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hh
    rintro _ ⟨f,rfl⟩
    change inner ℝ p (cellVolterra (cellResolventD2 f)) =
      -inner ℝ dp (cellVolterra (cellVolterra (cellResolventD2 f)))
    rw [volterra_resolventD2,volterra_resolventD]
    exact HG f
  rw [zero_jet_double_volterra HQ,zero_jet_volterra HQ] at HE
  exact HE

theorem two_zero_jets_second_pair {p dp z q dq h : CellL2}
    (HP : CellZeroTraceJet p dp z) (HQ : CellZeroTraceJet q dq h) :
    inner ℝ p h = -inner ℝ dp dq ∧ inner ℝ p h = inner ℝ q z := by
  have H1 := zero_derivative_jet_pair HQ.2 HP
  have H2 := zero_derivative_jet_pair HP.2 HQ
  rw [real_inner_comm dp dq,real_inner_comm p h] at H1
  rw [real_inner_comm q z] at H2
  constructor <;> linarith

theorem mulC_pair_swap (b : C(ℝ,ℝ)) (p q : CellL2) :
    inner ℝ (cellMulC b p) q = inner ℝ p (cellMulC b q) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_mulC_ae b p,cell_mulC_ae b q] with x hp hq
  simp only [hp,hq,Real.inner_apply]
  ring

/-- The complete derivative of b*p*q, at the same physical time. -/
theorem two_zero_jets_drift_pair {p dp z q dq h : CellL2}
    (HP : CellZeroTraceJet p dp z) (HQ : CellZeroTraceJet q dq h)
    (b db : C(ℝ,ℝ)) (hb : ∀ x, HasDerivAt b (db x) x) :
    inner ℝ p (cellMulC b dq) =
      -inner ℝ q (cellMulC b dp+cellMulC db p) := by
  have H := zero_derivative_jet_pair (zero_trace_derivative_mul HP.1 b db hb) HQ
  rw [mulC_pair_swap,real_inner_comm q (cellMulC b dp+cellMulC db p)] at H
  exact H

theorem mulC_neg (b : C(ℝ,ℝ)) (p : CellL2) :
    cellMulC (-b) p = -cellMulC b p := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (-b) p,cell_mulC_ae b p,
    Lp.coeFn_neg (cellMulC b p)] with x h1 h2 h3
  simp only [h1,h3,Pi.neg_apply,h2,ContinuousMap.neg_apply,neg_mul]

theorem mulC_sub (a b : C(ℝ,ℝ)) (p : CellL2) :
    cellMulC (a-b) p = cellMulC a p-cellMulC b p := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (a-b) p,cell_mulC_ae a p,cell_mulC_ae b p,
    Lp.coeFn_sub (cellMulC a p) (cellMulC b p)] with x h1 h2 h3 h4
  simp only [h1,h4,Pi.sub_apply,h2,h3,ContinuousMap.sub_apply,sub_mul]

/-- Full same-window spatial adjoint identity. The b' term is paid by
the actual difference c_forward=c_reverse-b', not discarded. -/
theorem two_zero_jets_same_window_pair {p dp z q dq h : CellL2}
    (HP : CellZeroTraceJet p dp z) (HQ : CellZeroTraceJet q dq h)
    (b db cr : C(ℝ,ℝ)) (hb : ∀ x, HasDerivAt b (db x) x) (d : ℝ) :
    (-d⁻¹^4)*inner ℝ z h + inner ℝ p
      ((-d⁻¹^2) • h + cellMulC (-b) dq + cellMulC (cr-db) q) =
    (-d⁻¹^4)*inner ℝ h z + inner ℝ q
      ((-d⁻¹^2) • z + cellMulC b dp + cellMulC cr p) := by
  have HD := two_zero_jets_drift_pair HP HQ b db hb
  rw [inner_add_right] at HD
  have Hdb : inner ℝ q (cellMulC db p)=inner ℝ p (cellMulC db q) :=
    (real_inner_comm _ _).trans (mulC_pair_swap db p q)
  have Hcr : inner ℝ q (cellMulC cr p)=inner ℝ p (cellMulC cr q) :=
    (real_inner_comm _ _).trans (mulC_pair_swap cr p q)
  simp only [mulC_neg,mulC_sub,inner_add_right,inner_sub_right,
    inner_smul_right,inner_neg_right]
  rw [two_zero_jets_second_pair HP HQ |>.2,real_inner_comm z h,Hcr]
  linarith

/-- The two original physical coefficient sets at ONE affine window. Their
formal-adjoint relation is proved from the actual KS slope derivative. -/
theorem same_window_physical_integrands_eq
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (t : ℝ) (ht : 0<t)
    (l d v e : ℝ) (hd : 0<d)
    {p dp z q dq h : CellL2}
    (HP : CellZeroTraceJet p dp z) (HQ : CellZeroTraceJet q dq h)
    (bf cf br cr : CellCoeffs)
    (hc : ∀ y : Icc (0:ℝ) 1,
      bf y = -(v+e*y.val-physicalKSHeightSlope φ hφ t (l+d*y.val))/d ∧
      cf y = deriv (physicalKSHeightSlope φ hφ t) (l+d*y.val)-e/(2*d) ∧
      br y = (v+e*y.val-physicalKSHeightSlope φ hφ t (l+d*y.val))/d ∧
      cr y = e/(2*d)) :
    (-d⁻¹^4)*inner ℝ z h + inner ℝ p
      ((-d⁻¹^2) • h + cellMultiplication bf dq + cellMultiplication cf q) =
    (-d⁻¹^4)*inner ℝ h z + inner ℝ q
      ((-d⁻¹^2) • z + cellMultiplication br dp + cellMultiplication cr p) := by
  let U := physicalKSHeightSlope φ hφ t
  have hU : ContDiff ℝ 4 U := physicalKSHeightSlope_space_contDiff_four φ hφ ht
  let B : C(ℝ,ℝ) := ⟨fun y => (v+e*y-U (l+d*y))/d,
    ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (hU.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).div_const d⟩
  let DB : C(ℝ,ℝ) := ⟨fun y => e/d-deriv U (l+d*y),
    continuous_const.sub ((hU.continuous_deriv (by decide)).comp
      (continuous_const.add (continuous_const.mul continuous_id)))⟩
  let CR : C(ℝ,ℝ) := ⟨fun _ => e/(2*d),continuous_const⟩
  have HB : ∀ x, HasDerivAt B (DB x) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => l+d*y) d x := by
      simpa only [mul_one,id_eq] using ((hasDerivAt_id x).const_mul d).const_add l
    have hu := ((hU.differentiable (by decide) (l+d*x)).hasDerivAt.comp x hlin)
    have hb := ((((hasDerivAt_id x).const_mul e).const_add v).sub hu).div_const d
    change HasDerivAt (fun y => (v+e*y-U (l+d*y))/d) (e/d-deriv U (l+d*x)) x
    convert hb using 1 <;>
      simp only [id_eq,mul_one,Pi.sub_apply,Function.comp_apply]
    field_simp [hd.ne']
  have hbf : bf=⟨fun y => (-B) y.val,(-B).continuous.comp continuous_subtype_val⟩ := by
    ext y
    change bf y = -((v+e*y.val-U (l+d*y.val))/d)
    rw [(hc y).1]
    dsimp [U]
    ring
  have hcf : cf=⟨fun y => (CR-DB) y.val,(CR-DB).continuous.comp continuous_subtype_val⟩ := by
    ext y
    change cf y = e/(2*d)-(e/d-deriv U (l+d*y.val))
    rw [(hc y).2.1]
    dsimp [U]
    field_simp [hd.ne']
    ring
  have hbr : br=⟨fun y => B y.val,B.continuous.comp continuous_subtype_val⟩ := by
    ext y
    exact (hc y).2.2.1
  have hcr : cr=⟨fun y => CR y.val,CR.continuous.comp continuous_subtype_val⟩ := by
    ext y
    exact (hc y).2.2.2
  rw [hbf,hcf,hbr,hcr]
  exact two_zero_jets_same_window_pair HP HQ B DB CR HB d

end KS.Stability
