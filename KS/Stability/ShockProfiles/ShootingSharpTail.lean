import KS.Stability.ShockProfiles.ShootingTail16
open Complex
namespace KS.Stability
theorem shot_sharp_value_tail (ε : ℝ) (z ζ : ℂ) (j : ℕ) (hj : j=0 ∨ j=2)
    (cap : ‖z‖≤1.01) (initial : ‖ζ‖≤1/2)
    (mass : ∀ n,15≤n → shockRowMass (shockCoefficients ε z) n≤(1/1000)*(1/5:ℝ)^n) :
    let F:=fun i:ℕ=>shockSpatialLayer ε z ζ j (i+15) 0
    Summable F ∧ ‖∑' i,F i‖≤2/10^11 := by
  intro F
  let G:=fun i:ℕ=>(1000:ℂ)*F i
  have cmp:=shot_uniform_jet_tail j hj
  have H:=shock_series_derivative_tail 16 j (by decide) 1.01 (by norm_num) G (by
    intro i
    have H:=shock_series_spatial_mode_bound ε z ζ j (i+15) 0 cap initial
    simp only [mul_zero,Real.exp_zero,mul_one] at H
    change ‖(1000:ℂ)*F i‖≤_;rw [norm_mul,Complex.norm_ofNat]
    have fee:=mul_le_mul_of_nonneg_right (mass (i+15) (by omega)) (show (0:ℝ)≤(1.01*((i+15:ℕ)+1:ℝ))^j by positivity)
    apply (mul_le_mul_of_nonneg_left (H.trans fee) (show (0:ℝ)≤1000 by norm_num)).trans_eq
    rw [show 16+i-1=i+15 by omega];push_cast;ring) cmp.1
  have small : ‖∑' i,G i‖≤2/10^8 := H.2.trans (by simpa using cmp.2.2.1)
  have S : Summable F := by
    have S:=H.1.mul_left (1000:ℂ)⁻¹
    simpa [G,←mul_assoc] using S
  refine ⟨S,?_⟩
  have val:=S.tsum_mul_left (1000:ℂ)
  change ‖∑' i,(1000:ℂ)*F i‖≤_ at small
  rw [val,norm_mul,Complex.norm_ofNat] at small
  linarith
end KS.Stability