import KS.Stability.Estimates.MixedWallEmbedding
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem mixed_reverse_cutoff_weak_derivative (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) {Q dQ : CellL2}
    (hQ : CellZeroTraceDerivative Q dQ) (q dq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x)
    (qz : MixedWallSupport lc dc lm dm q)
    (dqz : MixedWallSupport lc dc lm dm dq) :
    let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm)
    CellZeroTraceDerivative (cellMulC q (R Q))
      (cellMulC dq (R Q)+(dc/dm) • cellMulC q (R dQ)) := by
  intro R g dg hg
  have hp : ∀ x, HasDerivAt (q*g) ((dq*g+q*dg) x) x := fun x => (hq x).mul (hg x)
  have H := hQ (wallForwardC lc dc lm dm (q*g))
    ((dm/dc) • wallForwardC lc dc lm dm (dq*g+q*dg))
    (wall_forward_test_derivative lc dc lm dm (q*g) (dq*g+q*dg) hp)
  simp only [map_smul,map_add,inner_smul_right,inner_add_right] at H
  have Hq (a : C(ℝ,ℝ)) : cellRestrict (wallForwardC lc dc lm dm (q*a))=
      wallCoordinateTransfer lc dc lm dm (cellRestrict (q*a)) := by
    symm
    exact mixed_wall_coordinate_on_supported lc dc lm dm hc hm hsub _ (qz.mul a)
  have Hdq (a : C(ℝ,ℝ)) : cellRestrict (wallForwardC lc dc lm dm (dq*a))=
      wallCoordinateTransfer lc dc lm dm (cellRestrict (dq*a)) := by
    symm
    exact mixed_wall_coordinate_on_supported lc dc lm dm hc hm hsub _ (dqz.mul a)
  rw [Hdq,Hq,Hq] at H
  have hab : (dc/dm)*(dm/dc)=1 := by field_simp [hc.ne',hm.ne']
  have HH := congrArg (fun z : ℝ => (dc/dm)*z) H
  rw [← mul_assoc,hab,one_mul] at HH
  change inner ℝ (cellMulC q (ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) Q))
      (cellRestrict dg)=_
  rw [inner_add_left,real_inner_smul_left,wall_reverse_cutoff_test_pair,
    wall_reverse_cutoff_test_pair,wall_reverse_cutoff_test_pair]
  linarith

/-- At each inherited wall the mother clamped trace supplies the zero jet. -/
theorem mixed_reverse_cutoff_zero_trace_jet (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) {Q dQ ddQ : CellL2}
    (hQ : CellZeroTraceJet Q dQ ddQ) (q dq ddq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x) (hdq : ∀ x, HasDerivAt dq (ddq x) x)
    (qz : MixedWallSupport lc dc lm dm q)
    (dqz : MixedWallSupport lc dc lm dm dq)
    (ddqz : MixedWallSupport lc dc lm dm ddq) :
    let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm)
    CellZeroTraceJet (cellMulC q (R Q))
      (cellMulC dq (R Q)+(dc/dm) • cellMulC q (R dQ))
      (cellMulC ddq (R Q)+(2*(dc/dm)) • cellMulC dq (R dQ)+
        (dc/dm)^2 • cellMulC q (R ddQ)) := by
  intro R
  refine ⟨mixed_reverse_cutoff_weak_derivative lc dc lm dm hc hm hsub hQ.1 q dq hq qz dqz,?_⟩
  have H := zero_trace_derivative_add
    (mixed_reverse_cutoff_weak_derivative lc dc lm dm hc hm hsub hQ.1 dq ddq hdq dqz ddqz)
    (wall_zero_trace_derivative_smul
      (mixed_reverse_cutoff_weak_derivative lc dc lm dm hc hm hsub hQ.2 q dq hq qz dqz) (dc/dm))
  have he : (cellMulC ddq (R Q)+(dc/dm) • cellMulC dq (R dQ))+
      (dc/dm) • (cellMulC dq (R dQ)+(dc/dm) • cellMulC q (R ddQ))=
      cellMulC ddq (R Q)+(2*(dc/dm)) • cellMulC dq (R dQ)+
        (dc/dm)^2 • cellMulC q (R ddQ) := by
    module
  rwa [he] at H

end KS.Stability