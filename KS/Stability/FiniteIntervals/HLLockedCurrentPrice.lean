import KS.Stability.FiniteIntervals.HLRingError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Fixed-order exponential suppression, uniformly over actual contacts.
The logarithmic price comes from the barrier chosen before contact. -/
theorem finite_HL_ring_log {drop temp : ℝ} (hp : 0<temp) (N : ℕ)
    (floor : (N:ℝ)*temp*Real.log (1/temp)≤drop) :
    Real.exp (-drop/temp)≤temp^N := by
  have H := (div_le_div_of_nonneg_right floor hp.le)
  rw [mul_right_comm, mul_div_cancel_right₀ _ hp.ne'] at H
  rw [one_div,Real.log_inv] at H
  calc _ ≤ Real.exp ((N:ℝ)*Real.log temp) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [H])
       _ = _ := by rw [Real.exp_nat_mul,Real.exp_log hp]

/-- A signed cutoff current on the locked cap with a true pointwise flux
bound K/w has price O(temp²). The common mass has scale temp². -/
theorem finite_HL_locked_current_price {t y w temp drop c K : ℝ}
    (hw : 0<w) (small : w≤1) (hp : 0<temp) (hc : 0<c) (hK : 0≤K)
    (F ψ χ J : ℝ → ℝ → ℝ)
    (floor : 4*temp*Real.log (1/temp)≤drop) :
    let A := ∫ s in (t-3*w)..(t+3*w),∫ z in (y-3*w)..(y+3*w),finiteProtectedHLGibbsWeight ψ F χ temp s z
    let R := ∫ s in (t-3*w)..(t+3*w),∫ z in (y-3*w)..(y+3*w),Real.exp ((ψ s z-F s z)/temp)*J s z
    c*temp^2≤A →
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w),J s z≠0 →
       ψ s z-F s z≤-drop ∧ |J s z|≤K/w) →
    |R|/A≤(36*K/c)*temp^2 := by
  intro A R mass cap
  have H := finite_HL_ring_error (show t-3*w≤t+3*w by linarith) (show y-3*w≤y+3*w by linarith)
    hp (div_nonneg hK hw.le) F ψ χ J (mul_pos hc (sq_pos_of_pos hp)) mass cap
  have pay := finite_HL_ring_log hp 4 floor
  apply H.trans
  rw [show y+3*w-(y-3*w)=6*w by ring, show t+3*w-(t-3*w)=6*w by ring]
  apply (div_le_iff₀ (mul_pos hc (sq_pos_of_pos hp))).mpr
  have b₀ := mul_le_mul_of_nonneg_right pay (show 0≤36*K*w by positivity)
  have b₁ := mul_le_mul_of_nonneg_left small (show 0≤temp^4*(36*K) by positivity)
  field_simp [hw.ne',hc.ne']
  simp only [neg_div] at b₀
  nlinarith only [b₀,b₁]
end KS.Stability

