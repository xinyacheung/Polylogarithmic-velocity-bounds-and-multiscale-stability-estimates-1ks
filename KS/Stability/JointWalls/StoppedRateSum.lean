import KS.Stability.JointWalls.StoppedShellPrice
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Fixed-window near branching and the two far tails have already been
paid by the rectangular Schur factor. Their logarithmic price divided by
the true window age is summable down to the first stopped child. -/
theorem joint_wall_stopped_rate_sum (n : ℕ) (V k W : ℕ → ℝ)
    (m g ε ct K : ℝ) (hm : 1<m) (hg : 0<g ∧ g<1)
    (hε : 0<ε) (ctpos : 0<ct) (hK : 0≤K)
    (active : ∀ i<n,m≤V i) (next : ∀ i<n,V (i+1)=(V i)^(1-g))
    (hk : ∀ i<n,0≤k i) (hw : ∀ i<n,0≤W i) :
    let fee := fun i => 11232*K*Real.exp (-(k i*W i)/16)
    let debit := fun i => Real.log (9+3*fee i)/(ct*(V i)^ε)
    (∑ i∈Finset.range n,debit i)≤ (Real.log (9+33696*K)/ct)*m^(-ε)/(1-m^(-ε*g)) := by
  intro fee debit
  let L := Real.log (9+33696*K)/ct
  have hl : 0≤L := div_nonneg (Real.log_nonneg (by linarith only [hK])) ctpos.le
  have charge (i : ℕ) (hi : i<n) : debit i≤L*(V i)^(-ε) := by
    have e : Real.exp (-(k i*W i)/16)≤1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg (hk i hi) (hw i hi); linarith)
    have f : fee i≤11232*K := by
      exact (mul_le_mul_of_nonneg_left e (show 0≤11232*K by positivity)).trans_eq (mul_one _)
    have f0 : 0≤fee i := mul_nonneg (by positivity) (Real.exp_pos _).le
    have V0 : 0<V i := (zero_lt_one.trans hm).trans_le (active i hi)
    have lb := Real.log_le_log (show 0<9+3*fee i by positivity) (show 9+3*fee i≤9+33696*K by linarith only [f])
    dsimp only [debit,L]
    rw [Real.rpow_neg V0.le]
    exact (div_le_div_of_nonneg_right lb (mul_nonneg ctpos.le (Real.rpow_nonneg V0.le _))).trans_eq (by ring)
  let B := fun i => -(∑ j∈Finset.range i,debit j)
  have bd := stopped_scale_rate_chain_bound_first_stop n V B hm hg hε hl active next (by
    intro i hi
    dsimp only [B]
    rw [Finset.sum_range_succ]
    linarith only [charge i hi])
  simp only [B,Finset.range_zero,Finset.sum_empty,neg_zero] at bd
  dsimp only [L] at bd
  linarith only [bd]
end KS.Stability