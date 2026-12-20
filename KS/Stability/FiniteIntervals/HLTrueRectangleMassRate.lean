import KS.Stability.FiniteIntervals.HLTrueRectangleMass
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
private theorem normalized_lower_cost {L : ℝ} (hL : 1≤L) :
    Real.sqrt (2*L*Real.log (2+2*L))/L ≤ 3*L^(-(6/25:ℝ)) := by
  let R := L^((4:ℝ)⁻¹)
  have lp := zero_lt_one.trans_le hL
  have R1 : 1≤R := Real.one_le_rpow hL (by norm_num)
  have rp := zero_lt_one.trans_le R1
  have fourth : R^4=L := Real.rpow_inv_natCast_pow lp.le (by decide)
  have sq : 2+2*L≤(2*R^2)^2 := by rw [←fourth] at hL ⊢; nlinarith only [hL]
  have lg := Real.log_le_log (by positivity : 0<2+2*L) sq
  rw [Real.log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have small : Real.log (2+2*L)≤4*R^2 := by
    linarith only [lg,Real.log_le_sub_one_of_pos (show 0<2*R^2 by positivity)]
  have root : Real.sqrt (2*L*Real.log (2+2*L))≤3*R^3 := by
    apply (Real.sqrt_le_iff).mpr; refine ⟨by positivity,?_⟩
    have H := mul_le_mul_of_nonneg_left small (show 0≤2*L by positivity)
    rw [←fourth] at H ⊢
    nlinarith only [H,pow_nonneg rp.le 6]
  have bridge : 3*R^3/L=3*L^(-(1/4:ℝ)) := by
    rw [Real.rpow_neg lp.le,show (1/4:ℝ)=(4:ℝ)⁻¹ by norm_num]
    change 3*R^3/L=3*R⁻¹
    rw [←fourth]; field_simp [rp.ne']
  have rate := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-(1/4):ℝ)≤ -(6/25))
  exact (div_le_div_of_nonneg_right root lp.le).trans (bridge.trans_le (mul_le_mul_of_nonneg_left rate (by norm_num)))
/-- The selected HJ age 2L pays the entire first true rectangle mass with
the 6/25 height rate, stronger than the 1/20 entrance rate. -/
theorem finite_HL_true_rectangle_mass_rate (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a l h v A : ℝ) (hL : 1≤L) (ha : a<0) (hs : 0<s+r^4*(L*a))
    (hl : l≤ -10) (hh : 10≤h) (hv : |v|≤1) (hA : 0≤A)
    (hr : r^2≤1) (anti : (r^2)^2≤L^(-(6/25:ℝ))) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    (∀ t∈Icc (0:ℝ) 2,∀ x∈Icc l h,|U t x|≤1) →
    (∀ y∈Icc (-10:ℝ) 10,∀ w∈Icc (-10:ℝ) 10,|H 0 y-H 0 w-v*(y-w)|≤A*L^(-(6/25:ℝ))) →
    (∀ y∈Icc (-6:ℝ) 6,finiteProtectedHLValue (H 0) l h 2 y-H 2 y≤
      A*(Real.sqrt (2*L*Real.log (2+2*L))/L+2*(r^2)^2)) →
    (∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(U t (v*t+y)-v)^2)≤
      16*(6*A+2*(rayKernelCost 3+rayKernelCost 1))*L^(-(6/25:ℝ)) := by
  intro U H cap d e
  have lp := zero_lt_one.trans_le hL
  let rate := L^(-(6/25:ℝ))
  have J := finite_HL_true_rectangle_mass φ hφ p s x₀ r L a l h v _ _ lp ha hs hl hh hv cap d e
  have ca (n : ℕ) : 0≤rayKernelCost n :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)
  have unit : 1/L≤rate := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have cube : 1/L^3≤rate := (div_le_div_of_nonneg_left zero_le_one lp
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg lp.le (by linarith : 0≤L+1))])).trans unit
  have high := mul_le_mul_of_nonneg_right cube (ca 3)
  have high' := mul_le_mul_of_nonneg_left (show rayKernelCost 3/(4:ℝ)^3≤rayKernelCost 3 by linarith only [ca 3]) (inv_nonneg.mpr (pow_nonneg lp.le 3))
  simp only [one_div] at high
  have low := div_le_div_of_nonneg_right hr lp.le
  have low' := mul_le_mul_of_nonneg_left (show rayKernelCost 1/4≤rayKernelCost 1 by linarith only [ca 1])
      (div_nonneg (sq_nonneg r) lp.le)
  have low'' := mul_le_mul_of_nonneg_right (low.trans unit) (ca 1)
  have W := mul_le_mul_of_nonneg_left (normalized_lower_cost hL) hA
  have V := mul_le_mul_of_nonneg_left anti hA
  change _≤16*(6*A+2*(rayKernelCost 3+rayKernelCost 1))*rate
  change _≤16*(A*rate+A*(_+2*(r^2)^2)+2*(_+_)) at J
  change A*_≤A*(3*rate) at W
  change A*(r^2)^2≤A*rate at V
  linarith only [J,W,V,high,high',low',low'']
end KS.Stability
