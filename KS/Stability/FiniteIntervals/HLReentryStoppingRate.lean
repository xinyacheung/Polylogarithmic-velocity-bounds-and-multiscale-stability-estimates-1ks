import KS.Stability.FiniteIntervals.HLFirstSixthScales
namespace KS.Stability
/-- With the strengthened first mass k₀=K L^(1/6), the rational condition
d²¹≤λ⁴ gives the late pointwise rate using only terminal old-unit Lipschitz
control. When λ=c d⁵ it suffices to take d≤c⁴. -/
theorem finite_HL_reentry_stopping_rate {K L d l Bstop : ℝ} (K1 : 1≤K)
    (L1 : 1≤L) (dp : 0<d) (lp : 0<l) (rate : d^21≤l^4) (n : ℕ) :
    let k := K*L^(1/6:ℝ)
    let B := k*L/2
    let kN := d^n*k
    let BN := (d*l)^n*B
    BN≤Bstop → kN^25≤16*Bstop^4*K^21*L^(-(1/2:ℝ)) := by
  intro k B kN BN small
  have Kp := zero_lt_one.trans_le K1
  have Lp := zero_lt_one.trans_le L1
  have kp : 0<k := mul_pos Kp (Real.rpow_pos_of_pos Lp _)
  have bp : 0<B := by dsimp only [B]; positivity
  have bnpos : 0<BN := mul_pos (pow_pos (mul_pos dp lp) n) bp
  have d25 : d^25≤(d*l)^4 := by rw [mul_pow]; nlinarith only [mul_le_mul_of_nonneg_left rate (pow_nonneg dp.le 4)]
  have scale : (d^n)^25≤((d*l)^n)^4 := by simpa only [←pow_mul,mul_comm n] using pow_le_pow_left₀ (pow_nonneg dp.le 25) d25 n
  have s4 := pow_le_pow_left₀ bnpos.le small 4
  have base : k^25/B^4=16*K^21*L^(-(1/2:ℝ)) := by
    have split : k^25/B^4=16*K^21*((L^(1/6:ℝ))^21/L^4) := by
      dsimp only [B,k]; field_simp [Kp.ne',Lp.ne',(Real.rpow_pos_of_pos Lp (1/6:ℝ)).ne']; ring
    rw [split,←Real.rpow_natCast (L^(1/6:ℝ)) 21,←Real.rpow_mul Lp.le,←Real.rpow_natCast L 4,←Real.rpow_sub Lp]
    norm_num
  have frac : ((d*l)^n)^4≤Bstop^4/B^4 := (le_div_iff₀ (pow_pos bp 4)).mpr (by simpa only [BN,mul_pow] using s4)
  calc
    kN^25 = (d^n)^25*k^25 := mul_pow .. 
    _ ≤ (Bstop^4/B^4)*k^25 := mul_le_mul_of_nonneg_right (scale.trans frac) (pow_nonneg kp.le _)
    _ = Bstop^4*(k^25/B^4) := by ring
    _ = _ := by rw [base]; ring
theorem finite_HL_reentry_pick_d {c d : ℝ} (_cp : 0<c) (dp : 0<d) (small : d≤c^4) :
    d^21≤(c*d^5)^4 := by
  rw [mul_pow]; nlinarith only [mul_le_mul_of_nonneg_right small (pow_nonneg dp.le 20)]
/-- Convert the true cubic mass-to-point estimate to a uniform terminal
old-unit pointwise gain of L^(-1/30). -/
theorem finite_HL_reentry_point_rate {C J L k m : ℝ} (cp : 0<C) (jp : 0<J) (lp : 0<L)
    (_kp : 0<k) (mp : 0≤m) (small : k^25≤C*L^(-(1/2:ℝ))) (cubic : m^3≤4*J*k^5) :
    m≤((4*J)^5*C)^(1/15:ℝ)*L^(-(1/30:ℝ)) := by
  have power := pow_le_pow_left₀ (pow_nonneg mp 3) cubic 5
  rw [←pow_mul,mul_pow,←pow_mul] at power
  change m^15≤(4*J)^5*k^25 at power
  have H := power.trans (mul_le_mul_of_nonneg_left small (pow_nonneg (by positivity) 5))
  have lift := Real.rpow_le_rpow (pow_nonneg mp _) H (by norm_num : (0:ℝ)≤1/15)
  rw [←Real.rpow_natCast m 15,←Real.rpow_mul mp] at lift
  norm_num only [Nat.cast_ofNat,show (15:ℝ)*(1/15)=1 by norm_num,Real.rpow_one] at lift
  rw [←mul_assoc,Real.mul_rpow (mul_nonneg (pow_nonneg (by positivity) _) cp.le) (Real.rpow_nonneg lp.le _),←Real.rpow_mul lp.le] at lift
  convert lift using 1; norm_num
end KS.Stability
