import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Set Filter
namespace KS.Stability

/-- At the physical unit receiving scale the two-sided residual price
is bounded by a fixed constant times the amplitude to the power 7/8. -/
theorem actual_polylog_short_residual_powers (r : ℝ) (rp : 0<r) (r1 : r≤1) :
    Real.sqrt (2*r⁻¹*Real.log (2+2*r⁻¹))+2*(r^2)^2*r⁻¹+Real.sqrt r⁻¹
      ≤ 9*r^2*((r^3)⁻¹)^(7/8:ℝ) := by
  let L := r⁻¹
  have lp : 0<L := inv_pos.mpr rp
  have L1 : 1≤L := (one_le_inv₀ rp).mpr r1
  let Q := L^(5/8:ℝ)
  have Qp : 0<Q := Real.rpow_pos_of_pos lp _
  have Q1 : 1≤Q := Real.one_le_rpow L1 (by norm_num)
  have four : 2+2*L≤4*L := by linarith
  have log4 : Real.log (2+2*L)≤16*L^(1/4:ℝ) := by
    have H := Real.log_le_log (by linarith : 0<2+2*L) four
    have J := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos lp (1/4:ℝ))
    rw [Real.log_rpow lp] at J
    have K := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    rw [Real.log_mul (by norm_num) lp.ne'] at H
    have lp4 : 1≤L^(1/4:ℝ) := Real.one_le_rpow L1 (by norm_num)
    linarith only [H,J,K,lp4]
  have Qsq : Q^2=L*L^(1/4:ℝ) := by
    dsimp only [Q]
    calc
      _ = L^(5/4:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul lp.le]; norm_num
      _ = L^(1:ℝ)*L^(1/4:ℝ) := by rw [←Real.rpow_add lp]; norm_num
      _ = _ := by rw [Real.rpow_one]
  have logpos : 0≤Real.log (2+2*L) := Real.log_nonneg (by linarith)
  have sqrt₁ : Real.sqrt (2*L*Real.log (2+2*L))≤6*Q := by
    have P := mul_le_mul_of_nonneg_left log4 (show 0≤2*L by positivity)
    have S := Real.sq_sqrt (mul_nonneg (by positivity : 0≤2*L) logpos)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [S,mul_pow,Qsq]
    nlinarith only [P,mul_nonneg lp.le (Real.rpow_nonneg lp.le (1/4:ℝ))]
  have sqrt₂ : Real.sqrt L≤Q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have rr : 2*(r^2)^2*L≤2*Q := by
    have H : 2*(r^2)^2*L=2*r^3 := by dsimp only [L]; field_simp [rp.ne']
    rw [H]
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ rp.le r1).trans Q1) (by norm_num)
  have phys : r^2*((r^3)⁻¹)^(7/8:ℝ)=Q := by
    have e : (r^3)⁻¹=L^3 := by dsimp only [L]; rw [inv_pow]
    have r2 : r^2=L^(-(2:ℝ)) := by
      calc
        _ = (L^2)⁻¹ := by simp [L]
        _ = _ := by rw [←Real.rpow_natCast L 2,←Real.rpow_neg lp.le]; norm_num
    rw [e,r2,←Real.rpow_natCast L 3,←Real.rpow_mul lp.le,←Real.rpow_add lp]
    norm_num [Q]
  rw [mul_assoc (9:ℝ),phys]
  change Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L+Real.sqrt L≤9*Q
  linarith only [sqrt₁,sqrt₂,rr]

end KS.Stability
