import KS.Stability.Estimates.FullTangentFromPrimitive
open scoped NNReal
namespace KS.Stability

/-- Absorb the whole-line transfer cost once per final time. -/
theorem pair_cost_single_exp (D β L : ℝ) (hD : 1 ≤ D) (hβ : 1 ≤ β) (hL : 0 ≤ L)
    (t k W B : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ k) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hKcap : k ≤ D*Real.exp (β*t)) (hBcap : B ≤ D*Real.exp (β*t))
    (hwidth : W ≤ 24+116*k^4*t) :
    2000*k^2*(3*(1+1536*k*W*B)+1)*L ≤
      (2000*(4+3*1536*140)*L*D^9)*Real.exp ((9*β)*t) := by
  let H := D*Real.exp (β*t)
  have he : 1 ≤ Real.exp (β*t) := Real.one_le_exp (by nlinarith)
  have h₁ : 1 ≤ H := one_le_mul_of_one_le_of_one_le hD he
  have h₀ : 0 ≤ H := zero_le_one.trans h₁
  have htt : t ≤ H := by
    refine (show t ≤ β*t by nlinarith).trans ((le_add_of_nonneg_left (zero_le_one : (0:ℝ)≤1)).trans ?_)
    rw [add_comm]; exact (Real.add_one_le_exp _).trans (le_mul_of_one_le_left (Real.exp_pos _).le hD)
  have hW' : W ≤ 140*H^5 := by
    have hh := mul_le_mul (pow_le_pow_left₀ hk hKcap 4) htt ht (pow_nonneg h₀ 4)
    have hh' : k^4*t ≤ H^5 := by simpa only [pow_succ] using hh
    linarith only [hwidth,hh',one_le_pow₀ h₁ (n:=5)]
  have hp := mul_le_mul (mul_le_mul hKcap hW' hW h₀) hBcap hB (mul_nonneg h₀ (by positivity))
  have hnear : 3*(1+1536*k*W*B)+1 ≤ (4+3*1536*140)*H^7 := by
    have hh : k*W*B ≤ 140*H^7 := hp.trans_eq (by ring)
    linarith only [hh,one_le_pow₀ h₁ (n:=7)]
  have hh := mul_le_mul (pow_le_pow_left₀ hk hKcap 2) hnear (by positivity) (pow_nonneg h₀ 2)
  have hpoly : 2000*k^2*(3*(1+1536*k*W*B)+1)*L ≤ 2000*(4+3*1536*140)*L*H^9 := by
    have hm := mul_le_mul_of_nonneg_right hh hL
    linarith only [hm]
  exact hpoly.trans_eq (by dsimp only [H]; rw [mul_pow,← Real.exp_nat_mul]; push_cast; ring_nf)

end KS.Stability