import KS.Stability.Flanks.GateReferenceSum
open Set MeasureTheory Filter
namespace KS.Stability

/-- On a closed physical window the same two time-integrable measured
platforms supply a nonnegative transition majorant, including both endpoints. -/
theorem macro_flank_gate_platform_interval {a b T V h B P W : ℝ} (_ab : a≤b) (len : b-a≤T)
    (vp : 0≤V) (hp : 0≤h) (bp : 0≤B) (pp : 0≤P)
    (QL QR : ℝ→ℝ) (iL : IntervalIntegrable QL volume a b) (iR : IntervalIntegrable QR volume a b)
    (pos : ∀ t∈Icc a b,0≤QL t ∧ 0≤QR t)
    (budgetL : (∫ t in a..b,QL t)≤W) (budgetR : (∫ t in a..b,QR t)≤W) :
    let J:=fun t=>B*(h*V)*V^2+P*(QL t+QR t)
    IntervalIntegrable J volume a b ∧ (∀ t∈Icc a b,0≤J t) ∧ (∫ t in a..b,J t)≤T*B*(h*V)*V^2+P*(2*W) := by
  intro J
  have int : IntervalIntegrable (fun t=>P*(QL t+QR t)) volume a b:=(iL.add iR).const_mul _
  have K : 0≤B*(h*V)*V^2:=by positivity
  refine ⟨intervalIntegrable_const.add int,fun t ht=>add_nonneg K (mul_nonneg pp (add_nonneg (pos t ht).1 (pos t ht).2)),?_⟩
  dsimp only [J]
  rw [intervalIntegral.integral_add intervalIntegrable_const int,intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_add iL iR]
  have sum := mul_le_mul_of_nonneg_left (add_le_add budgetL budgetR) pp
  linarith only [mul_le_mul_of_nonneg_right len K,sum]
end KS.Stability
