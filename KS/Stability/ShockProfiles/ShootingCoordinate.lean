import KS.Stability.ShockProfiles.ShootingDerivativePrice
import KS.Stability.ShockProfiles.SeriesSmoothJets
open Set Complex
namespace KS.Stability
/-- Derivatives of the full shooting map along real lines in the parameter disk. -/
theorem shock_series_shooting_coordinate (ε : ℝ) (z η : ℂ) (j : ℕ)
    (w : ℝ → ℂ) (a b x : ℝ) (hx : x ∈ Ioo a b)
    (dw : ∀ t ∈ Ioo a b, HasDerivAt w η t)
    (inside : ∀ t ∈ Ioo a b, ‖w t‖ ≤ 1/2)
    (cap : ‖z‖ ≤ 1.01) (unit : ‖η‖ ≤ 1)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n ≤ (1/5:ℝ)^n) :
    HasDerivAt (fun t => ∑' n,shockSpatialLayer ε z (w t) j n 0)
      (∑' n,shockShotDerivative ε z (w x) η j n) x := by
  let fee := fun n : ℕ => 2*(1.01:ℝ)^j*(((n:ℝ)+1)^(j+1)*(1/5:ℝ)^n)
  have summ : Summable fee := by
    have H := summable_pow_mul_geometric_of_norm_lt_one (j+1) (r:=(1/5:ℝ)) (by norm_num)
    have D := ((summable_nat_add_iff 1).mpr H).mul_left (10*(1.01:ℝ)^j)
    apply D.congr
    intro n; dsimp only [fee];push_cast;rw [pow_succ (1/5:ℝ)];ring
  have pay (n : ℕ) (t : ℝ) (ht : t∈Ioo a b) :
      ‖shockShotDerivative ε z (w t) η j n‖ ≤ fee n := by
    apply (shock_series_shooting_layer_price ε z (w t) η j n cap (inside t ht) unit).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mass n) (by positivity)) (by positivity)).trans_eq
    dsimp only [fee];rw [mul_pow,pow_succ];ring
  have init : Summable (fun n => shockSpatialLayer ε z (w x) j n 0) := by
    apply Summable.of_norm_bounded summ
    intro n
    have H := shock_series_spatial_mode_bound ε z (w x) j n 0 cap (inside x hx)
    simp only [mul_zero,Real.exp_zero,mul_one] at H
    apply H.trans
    have A := mul_le_mul_of_nonneg_right (mass n) (show (0:ℝ)≤(1.01*((n:ℝ)+1))^j by positivity)
    apply A.trans
    dsimp only [fee];rw [mul_pow,pow_succ]
    have hn : (0:ℝ)≤n := Nat.cast_nonneg _
    nlinarith only [mul_nonneg (show (0:ℝ)≤1.01^j*(((n:ℝ)+1)^j*(1/5:ℝ)^n) by positivity) hn,
      (show (0:ℝ)≤1.01^j*(((n:ℝ)+1)^j*(1/5:ℝ)^n) by positivity)]
  exact hasDerivAt_tsum_of_isPreconnected summ isOpen_Ioo isPreconnected_Ioo
    (fun n t ht => shock_series_shooting_layer_deriv ε z η j n (dw t ht))
    pay hx init hx
end KS.Stability