import KS.Stability.Estimates.ShellTimeCauchy
open Real
namespace KS.Stability
/-- Uniform absolute cost of one separated shell. The entire frequency
polynomial is paid by part of this mother's own exponential tail. -/
theorem separated_shell_cost (k r T K : ℝ) (hk : 1≤k) (hr : 1≤r) (hK : 0≤K)
    (h : 1032*k^4*T≤k*r) :
    78*((6+k)*(K/r)+2*(K/r^2))*Real.exp (129*k^4*T-k*(r/4)) ≤
      11232*K*Real.exp (-(k*r)/16) := by
  have hk0 := zero_le_one.trans hk
  have hr0 := zero_lt_one.trans_le hr
  have hK1 : K/r≤K := (div_le_iff₀ hr0).mpr (le_mul_of_one_le_right hK hr)
  have hK2 : K/r^2≤K := (div_le_iff₀ (sq_pos_of_pos hr0)).mpr (le_mul_of_one_le_right hK (one_le_pow₀ hr))
  have hcoef : (6+k)*(K/r)+2*(K/r^2)≤9*k*K := by
    nlinarith only [mul_le_mul_of_nonneg_left hK1 (show 0≤6+k by linarith),hK2,
      mul_le_mul_of_nonneg_right hk hK]
  have hsmall : k≤16*Real.exp (k*r/16) := by
    nlinarith only [Real.add_one_le_exp (k*r/16), le_mul_of_one_le_right hk0 hr]
  have htime : 129*k^4*T-k*(r/4)≤ -(k*r)/8 := by linarith only [h]
  calc
    _ ≤ 78*(9*k*K)*Real.exp (-(k*r)/8) := mul_le_mul (by linarith only [hcoef])
        (Real.exp_le_exp.mpr htime) (Real.exp_pos _).le (by positivity)
    _ ≤ 78*(9*(16*Real.exp (k*r/16))*K)*Real.exp (-(k*r)/8) := by gcongr
    _ = _ := by
      have he : k*r/16+ -(k*r)/8= -(k*r)/16 := by ring
      rw [← he,Real.exp_add]
      ring
end KS.Stability