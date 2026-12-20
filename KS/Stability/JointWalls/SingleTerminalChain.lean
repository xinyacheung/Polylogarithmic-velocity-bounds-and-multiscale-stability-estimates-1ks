import KS.Stability.FiniteIntervals.HLReverseWeightedChain
import KS.Stability.FiniteIntervals.HLGridRateCharge
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Each rate is tested only on the unique adjoint suffix of the given
terminal datum. The rates and their distribution may depend on that
single datum, and only their total is bounded. -/
theorem joint_wall_single_terminal_chain {N : ℕ} (S : Fin N→WallOp) (B : Fin (N+1)→C(ℝ,ℝ))
    (g : CellL2) (fee : Fin N→ℝ) (U : ℝ) (total : ∑ i,fee i≤U) :
    let J:=fun i : Fin N=>jointWallConjugatedFlow (B i.castSucc) (B i.succ) (S i)
    let R:=wallReverseNodes J
    let e:=Fin.last N
    let X:=jointWallConjugatedFlow (B 0) (B e) (wallForwardNodes S e)
    (∀ i,‖ContinuousLinearMap.adjoint (J i) (R i.succ g)‖≤Real.exp (fee i)*‖R i.succ g‖) →
    ‖ContinuousLinearMap.adjoint X g‖≤Real.exp U*‖g‖ := by
  intro J R e X pay
  have terminal : R e g=g:=by simp [R,e,wallReverseNodes]
  have start : ContinuousLinearMap.adjoint X g=R 0 g:=by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    have H:=joint_wall_canonical_conservation J x g e
    change inner ℝ (wallForwardNodes J e x) (R e g)=_ at H
    rw [terminal] at H
    simpa only [J,X,joint_wall_conjugated_nodes] using H
  have chain (i : Fin (N+1)) : ‖R 0 g‖≤Real.exp (Fin.partialSum fee i)*‖R i g‖:=by
    induction i using Fin.induction with
    | zero=>simp
    | succ i ih=>
      have step:=pay i
      have eqn : R i.castSucc g=ContinuousLinearMap.adjoint (J i) (R i.succ g):=by
        simp only [R,wallReverseNodes,Fin.reverseInduction_castSucc,ContinuousLinearMap.comp_apply]
      rw [←eqn] at step
      have H:=ih.trans (mul_le_mul_of_nonneg_left step (Real.exp_pos _).le)
      rw [Fin.partialSum_succ,Real.exp_add,mul_assoc]
      exact H
  have full : Fin.partialSum fee e=∑ i,fee i:=by
    simp only [e,Fin.partialSum,Fin.val_last]
    rw [List.take_of_length_le (by simp),Fin.sum_ofFn]
  have H:=chain e
  rw [terminal,full] at H
  rw [start]
  exact H.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr total) (norm_nonneg _))
end KS.Stability