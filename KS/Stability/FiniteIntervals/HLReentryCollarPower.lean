import KS.Stability.FiniteIntervals.HLFirstSixthScales
namespace KS.Stability
/-- The spatial side series is O(L^(11/10)) in the old natural units,
including the log growth of every old cap carried to a late, small-k layer. -/
theorem finite_HL_reentry_collar_power {L K J d : ℝ} (L1 : 1≤L) (K1 : 1≤K)
    (J1 : 1≤J) (dp : 0<d) (d1 : d≤1) :
    let k := K*L^(1/6:ℝ)
    let B := k*L/2
    let G := 1+Real.log (2+2*J+B)
    let P := 21+Real.log (2+2*J+K)+Real.log (d⁻¹^5)
    2*(B/k)*(G+Real.log (d⁻¹^5))≤P*L^(11/10:ℝ) := by
  intro k B G P
  have lp := zero_lt_one.trans_le L1
  have kp := zero_lt_one.trans_le K1
  have knp : 0<k := mul_pos kp (Real.rpow_pos_of_pos lp _)
  have bp : 0<B := by dsimp only [B]; positivity
  have D1 : 1≤d⁻¹^5 := one_le_pow₀ ((one_le_inv₀ dp).mpr d1)
  have dl := Real.log_nonneg D1
  have lc := Real.log_nonneg (by linarith only [J1,K1] : 1≤2+2*J+K)
  have kpower : L^(1/6:ℝ)≤L := by simpa using Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (1/6:ℝ)≤1)
  have barg : B≤K*L^2 := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kpower kp.le) lp.le
    dsimp only [B,k]; nlinarith only [H,mul_nonneg (mul_nonneg kp.le (Real.rpow_nonneg lp.le (1/6:ℝ))) lp.le]
  have logcap : Real.log (2+2*J+B)≤Real.log (2+2*J+K)+2*Real.log L := by
    have sq1 : 1≤L^2 := one_le_pow₀ L1
    have arg : 2+2*J+B≤(2+2*J+K)*L^2 := by nlinarith only [barg,mul_le_mul_of_nonneg_left sq1 (show 0≤2+2*J by linarith)]
    have l := Real.log_le_log (by linarith only [J1,bp]) arg
    rwa [Real.log_mul (by positivity) (pow_ne_zero _ lp.ne'),Real.log_pow,Nat.cast_ofNat] at l
  have scale : 2*(B/k)=L := by dsimp only [B]; field_simp [knp.ne']
  have lpw : 1≤L^(1/10:ℝ) := Real.one_le_rpow L1 (by norm_num)
  have logL := Real.log_le_rpow_div lp.le (by norm_num : (0:ℝ)<1/10)
  have growth : G+Real.log (d⁻¹^5)≤P*L^(1/10:ℝ) := by
    dsimp only [G,P]; nlinarith only [logcap,logL,lpw,mul_le_mul_of_nonneg_left lpw lc,mul_le_mul_of_nonneg_left lpw dl]
  have lump := mul_le_mul_of_nonneg_left growth lp.le
  rw [scale,show (11/10:ℝ)=1+1/10 by norm_num,Real.rpow_add lp,Real.rpow_one]
  nlinarith only [lump]
end KS.Stability
