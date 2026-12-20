import KS.Stability.Localization.InteractionReduced
namespace KS.Stability
theorem local_pair_product_abs (a b c d : ℝ) : |a*b-c*d|≤(|a|+|c|)*(|b|+|d|) := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  nlinarith only [mul_nonneg (abs_nonneg a) (abs_nonneg d),mul_nonneg (abs_nonneg c) (abs_nonneg b)]
/-- Differences of true local source and flux at the two translated
endpoints are paid by the sums of their first two absolute jets. -/
theorem local_interaction_pair_prices (u v : ℕ→ℝ) {ν η : ℝ} (vp : 0≤ν) (ep : 0≤η) :
    let Z := fun i => |v i|+|u i|
    |v 2+u 2|≤Z 2 ∧ |v 1-u 1|≤Z 1 ∧ |v 0-u 0|≤Z 0 ∧
    |v 1*v 2-u 1*u 2|≤Z 1*Z 2 ∧ |v 0*v 2-u 0*u 2|≤Z 0*Z 2 ∧
    |v 0*v 1-u 0*u 1|≤Z 0*Z 1 ∧
    |(v 1-u 1)*(v 2+u 2)+(v 1*v 2-u 1*u 2)|≤2*(Z 1*Z 2) ∧
    |(-ν*(v 2)^2+η*(v 1)^2)-(-ν*(u 2)^2+η*(u 1)^2)|≤ν*(Z 2)^2+η*(Z 1)^2 ∧
    |(v 0)^3-(u 0)^3|≤|v 0|^3+|u 0|^3 := by
  intro Z
  have P₁ := local_pair_product_abs (v 1) (v 2) (u 1) (u 2)
  have PP (i : ℕ) : |(v i)^2-(u i)^2|≤(Z i)^2 := by
    simpa only [Z,pow_two] using local_pair_product_abs (v i) (v i) (u i) (u i)
  refine ⟨abs_add_le ..,abs_sub ..,abs_sub ..,P₁,local_pair_product_abs ..,local_pair_product_abs ..,?_,?_,?_⟩
  · apply (abs_add_le ..).trans
    rw [abs_mul]
    have first := mul_le_mul (abs_sub (v 1) (u 1)) (abs_add_le (v 2) (u 2)) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    dsimp only [Z]; linarith only [first,P₁]
  · rw [show -ν*(v 2)^2+η*(v 1)^2-(-ν*(u 2)^2+η*(u 1)^2)= -ν*((v 2)^2-(u 2)^2)+η*((v 1)^2-(u 1)^2) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg vp,abs_of_nonneg ep]
    exact add_le_add (mul_le_mul_of_nonneg_left (PP 2) vp) (mul_le_mul_of_nonneg_left (PP 1) ep)
  · exact (abs_sub ((v 0)^3) ((u 0)^3)).trans_eq (by rw [abs_pow,abs_pow])
end KS.Stability