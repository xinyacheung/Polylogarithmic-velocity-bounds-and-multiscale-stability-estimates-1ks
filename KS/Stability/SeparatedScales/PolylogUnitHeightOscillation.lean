import KS.Stability.SeparatedScales.PolylogPathClockPrice
open Real
namespace KS.Stability
/-- In the large-background contradiction regime, the true unit-clock
height estimate yields a small normalized height oscillation on every
fixed size box. All constants are set before selecting the time. -/
theorem polylog_unit_height_oscillation (C B L : ℝ) (cp : 0≤C) (bp : 0≤B) (lp : 0≤L) :
    ∃ K : ℝ,0≤K ∧ ∀ (M T D : ℝ),1≤M → D≤C*M^(7/8:ℝ) →
    Real.log (2+M*T)≤M^(1/32:ℝ) →
    ∀ H : ℝ→ℝ,(∀ x y,|H y-H x|≤(B+4*(1+Real.log (2+M*T)/Real.log 2)*Real.sqrt C*M^(15/16:ℝ))*|y-x|+2*D) →
    ∀ x y,|y-x|≤L → |H y/M-H x/M|≤K*M^(-(1/32:ℝ)) := by
  let c := 4*(1+1/Real.log 2)*Real.sqrt C
  have lg : 0<Real.log 2 := Real.log_pos (by norm_num)
  have cq : 0≤c := by dsimp [c]; positivity
  let K := (B+c)*L+2*C
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro M T D big dmax logcap H mod x y close
  have mp : 0<M := zero_lt_one.trans_le big
  have q1 : 1≤M^(1/32:ℝ) := Real.one_le_rpow big (by norm_num)
  have q2 : 1≤M^(31/32:ℝ) := Real.one_le_rpow big (by norm_num)
  have q3 : M^(7/8:ℝ)≤M^(31/32:ℝ) := Real.rpow_le_rpow_of_exponent_le big (by norm_num)
  have sum : M^(1/32:ℝ)*M^(15/16:ℝ)=M^(31/32:ℝ) := by rw [←Real.rpow_add mp]; norm_num
  have Lg : 1+Real.log (2+M*T)/Real.log 2≤(1+1/Real.log 2)*M^(1/32:ℝ) := by
    have H := div_le_div_of_nonneg_right logcap lg.le
    rw [show (1+1/Real.log 2)*M^(1/32:ℝ)=M^(1/32:ℝ)+M^(1/32:ℝ)/Real.log 2 by ring]
    linarith
  have gain : 4*(1+Real.log (2+M*T)/Real.log 2)*Real.sqrt C*M^(15/16:ℝ)≤c*M^(31/32:ℝ) := by
    rw [←sum]; dsimp only [c]
    nlinarith only [mul_le_mul_of_nonneg_right Lg (mul_nonneg (Real.sqrt_nonneg C) (Real.rpow_nonneg mp.le (15/16:ℝ)))]
  have price := mul_le_mul (add_le_add (show B≤B*M^(31/32:ℝ) by nlinarith only [mul_le_mul_of_nonneg_left q2 bp]) gain) close
    (abs_nonneg _) (by positivity)
  have r := mod x y
  have budget : |H y-H x|≤K*M^(31/32:ℝ) := by
    dsimp only [K]
    nlinarith only [r,price,dmax,mul_le_mul_of_nonneg_left q3 cp]
  rw [←sub_div,abs_div,abs_of_pos mp,div_le_iff₀ mp]
  have pay : M^(-(1/32:ℝ))*M=M^(31/32:ℝ) := by rw [←Real.rpow_add_one mp.ne']; norm_num
  simpa only [mul_assoc,pay] using budget

end KS.Stability