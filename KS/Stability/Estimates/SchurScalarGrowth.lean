import KS.Stability.PhysicalSpace.NearClocks
import KS.Stability.Estimates.OneWindowFromOccupation

namespace KS.Stability

/-- All dependence on the cost in the Schur constant reduces to one
exponential; the remaining factors are fixed before the window is chosen. -/
theorem schur_scalar_growth (w v D L g q Z : ℝ) (hw : 0 < w)
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hL : 0 ≤ L) (hg : 0 ≤ g) :
    let N := Real.sqrt (((v+D*g)/w)*Real.exp (L*g))
    let C := (max N (Real.sqrt 2)/q)*Z
    C*C ≤ ((v+D)/w+2)*(Z/q)^2*Real.exp ((1+L)*g) := by
  intro N C
  have he := Real.add_one_le_exp g
  have hx : v+D*g ≤ (v+D)*Real.exp g := by
    have H := mul_le_mul_of_nonneg_left he (add_nonneg hv hD)
    nlinarith only [H,hD,mul_nonneg hv hg]
  have hN : N^2 ≤ (v+D)/w*Real.exp ((1+L)*g) := by
    dsimp only [N]
    rw [Real.sq_sqrt (by positivity),add_mul,one_mul,Real.exp_add]
    have H := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx hw.le) (Real.exp_nonneg (L*g))
    convert H using 1; ring
  have hM : (max N (Real.sqrt 2))^2 ≤ ((v+D)/w+2)*Real.exp ((1+L)*g) := by
    have H := Real.one_le_exp (show 0 ≤ (1+L)*g by positivity)
    rcases le_total N (Real.sqrt 2) with hn | hn
    · rw [max_eq_right hn,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith only [H,mul_nonneg (div_nonneg (add_nonneg hv hD) hw.le) (Real.exp_nonneg ((1+L)*g))]
    · rw [max_eq_left hn]
      linarith only [hN,Real.exp_pos ((1+L)*g)]
  have H := mul_le_mul_of_nonneg_right hM (sq_nonneg (Z/q))
  dsimp only [C]
  convert H using 1 <;> ring

end KS.Stability
