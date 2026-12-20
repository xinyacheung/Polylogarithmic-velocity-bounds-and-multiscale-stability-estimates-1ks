import KS.Stability.FiniteIntervals.HLFirstUnitScales
namespace KS.Stability
/-- The receiving logarithmic spatial collar and its Galilean history fit
the same physical first-layer power as all earlier source protection costs. -/
theorem finite_HL_first_unit_collar_price {A C K L r : ℝ} (hA : 1≤A)
    (hC : 1≤C) (hK : 1≤K) (hL : 1≤L) (hr : 0<r) :
    let k := K*L^(19/100:ℝ)
    let B := k*L/2
    let rs := r/k
    let D := B^(3/2:ℝ)
    let S := C*B*(1+Real.log (2+A+B))
    let P := C*(21+Real.log (2+A+K))+20
    rs*S+(r^3)⁻¹*(rs^4*D)+2*(r^3)⁻¹*(r^4*L)+11*(r*L)≤P*(r*L^(11/10:ℝ)) ∧
      rs^4*D+2*(r^4*L)≤3*(r^4*L^(11/10:ℝ)) := by
  intro k B rs D S P
  have lp := zero_lt_one.trans_le hL
  have kp := zero_lt_one.trans_le hK
  obtain ⟨kpos,_,history,_⟩ := finite_HL_first_unit_scales hL hK
  change 0<k at kpos
  change k^(-4:ℝ)*D≤L^(41/40:ℝ) at history
  have bpos : 0<B := by dsimp [B]; positivity
  have pow1 : L≤L^(11/10:ℝ) := by simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1:ℝ)≤11/10)
  have past' : k^(-4:ℝ)*D≤L^(11/10:ℝ) := history.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have kinv : k^(-4:ℝ)=(k^4)⁻¹ := by rw [Real.rpow_neg kpos.le]; norm_num
  have oldprice : rs^4*D≤r^4*L^(11/10:ℝ) := by
    calc
      _ = r^4*(k^(-4:ℝ)*D) := by rw [kinv]; dsimp [rs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left past' (pow_nonneg hr.le _)
  have ke : L^(19/100:ℝ)≤L := by simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (19/100:ℝ)≤1)
  have bcap : B≤K*L^2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ke kp.le) lp.le
    dsimp only [B,k]; nlinarith only [this,mul_nonneg (mul_nonneg kp.le (Real.rpow_nonneg lp.le (19/100:ℝ))) lp.le]
  have logcap : Real.log (2+A+B)≤Real.log (2+A+K)+2*Real.log L := by
    have sq1 : 1≤L^2 := one_le_pow₀ hL
    have arg : 2+A+B≤(2+A+K)*L^2 := by nlinarith only [bcap,mul_le_mul_of_nonneg_left sq1 (show 0≤2+A by linarith)]
    have l := Real.log_le_log (by linarith only [hA,bpos]) arg
    rwa [Real.log_mul (by positivity) (pow_ne_zero _ lp.ne'),Real.log_pow,Nat.cast_ofNat] at l
  let G := 21+Real.log (2+A+K)
  have g : 0≤Real.log (2+A+K) := Real.log_nonneg (by linarith)
  have t1 : 1≤L^(1/10:ℝ) := Real.one_le_rpow hL (by norm_num)
  have small := Real.log_le_rpow_div lp.le (by norm_num : (0:ℝ)<1/10)
  have bump : 1+Real.log (2+A+B)≤G*L^(1/10:ℝ) := by
    dsimp only [G]; nlinarith only [logcap,small,t1,mul_le_mul_of_nonneg_left t1 g]
  have collar : rs*S≤C*G*(r*L^(11/10:ℝ)) := by
    have fg := mul_le_mul_of_nonneg_left bump (show 0≤r*C*L by positivity)
    have rid : rs*S=(r*C*L)*(1+Real.log (2+A+B))/2 := by dsimp only [rs,S,B]; field_simp [kpos.ne']
    have split : L^(11/10:ℝ)=L*L^(1/10:ℝ) := by rw [show (11/10:ℝ)=1+1/10 by norm_num,Real.rpow_add lp,Real.rpow_one]
    have lc := Real.log_nonneg (by linarith only [hA,bpos] : 1≤2+A+B)
    rw [rid,split]
    nlinarith only [fg,mul_nonneg (show 0≤r*C*L by positivity) (show 0≤1+Real.log (2+A+B) by linarith)]
  have scale : (r^3)⁻¹*r^4=r := by field_simp [hr.ne']
  have drift := mul_le_mul_of_nonneg_left oldprice (inv_nonneg.mpr (pow_nonneg hr.le 3))
  rw [←mul_assoc ((r^3)⁻¹) (r^4),scale] at drift
  have oldL := mul_le_mul_of_nonneg_left pow1 hr.le
  have timeL := mul_le_mul_of_nonneg_left pow1 (pow_nonneg hr.le 4)
  constructor
  · have const : 2*(r^3)⁻¹*(r^4*L)=2*(r*L) := by field_simp [hr.ne']
    rw [const]; dsimp only [P,G] at *
    nlinarith only [collar,drift,oldL,mul_nonneg hr.le (Real.rpow_nonneg lp.le (11/10:ℝ))]
  · linarith only [oldprice,timeL]
end KS.Stability
