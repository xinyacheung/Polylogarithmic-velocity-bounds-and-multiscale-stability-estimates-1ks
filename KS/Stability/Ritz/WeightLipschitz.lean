import KS.Stability.Ritz.TruncatedJets
open Finset Complex
namespace KS.Stability
theorem ritz_wave_slope_cap (ε : ℝ) (z ζ : ℂ) (zp : 0≤z.re) (zcap : ‖z‖≤1.01)
    (cap : ‖ζ‖≤1/2) (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (x : ℝ) (hx : 0≤x) :
    |(∑' n,shockSpatialLayer ε z ζ 1 n x).re|≤101/64 := by
  let a:=fun n : ℕ=>((n:ℝ)+1)*(1/5:ℝ)^n
  have H : HasSum a (25/16:ℝ) := by
    convert hasSum_choose_mul_geometric_of_norm_lt_one' 1 (r:=(1/5:ℝ)) (by norm_num) using 1 <;> norm_num [a,Nat.cast_add]
  have pay (n : ℕ) : ‖shockSpatialLayer ε z ζ 1 n x‖≤(101/100)*a n := by
    have B:=shock_series_spatial_mode_bound ε z ζ 1 n x zcap cap
    have expb : Real.exp (-(((n:ℝ)+1)*z.re)*x)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx)
    simp only [pow_one] at B
    apply B.trans
    have K:=mul_le_mul (mul_le_mul_of_nonneg_right (mass n) (show 0≤1.01*((n:ℝ)+1) by positivity)) expb (Real.exp_pos _).le (by positivity)
    dsimp [a];nlinarith only [K]
  have S:=H.mul_left (101/100:ℝ)
  have V:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) pay S.summable
  exact ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm V)).trans ((V.tsum_le_tsum pay S.summable).trans_eq (S.tsum_eq.trans (by norm_num)))
theorem ritz_cell_weight_floor {u v w : ℝ} (low : 62/100≤w)
    (mid : |1-3/20*v^4-(w+1/125)|≤1/10^7) (steep : |u-v|≤(101/64)/256) :
    w≤1-3/20*u^4 := by
  have vcap : |v|≤1.26 := by
    have B:=(abs_le.mp mid).1
    by_contra! h
    have H:=pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤1.26) (by decide : 4≠0)
    rw [←abs_pow,abs_of_nonneg (show 0≤v^4 by positivity)] at H
    nlinarith
  have U : |u|≤1.267 := by have H:=abs_add_le (u-v) v;rw [sub_add_cancel] at H;linarith
  have V : |v|≤1.267 := vcap.trans (by norm_num)
  have C : |u^4-v^4|≤4*(1.267:ℝ)^3*((101/64)/256) := by
    rw [show u^4-v^4=(u-v)*(u+v)*(u^2+v^2) by ring,abs_mul,abs_mul]
    have uv:= (abs_add_le u v).trans (add_le_add U V)
    have sq:= (abs_add_le (u^2) (v^2)).trans (add_le_add (show |u^2|≤1.267^2 by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) U 2) (show |v^2|≤1.267^2 by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) V 2))
    nlinarith only [mul_le_mul (mul_le_mul steep uv (abs_nonneg _) (by norm_num)) sq (abs_nonneg _) (by norm_num)]
  nlinarith only [(abs_le.mp mid).1,(abs_le.mp C).2]
end KS.Stability
