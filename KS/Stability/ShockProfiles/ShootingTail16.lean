import KS.Stability.ShockProfiles.ShootingSumEnclosure
import KS.Stability.ShockProfiles.ShootingPhysicalRoot
open Complex Finset
namespace KS.Stability
theorem shot_value_tail16 (ε : ℝ) (z ζ : ℂ) (j : ℕ) (hj : j=0 ∨ j=2)
    (cap : ‖z‖≤1.01) (initial : ‖ζ‖≤1/2)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) :
    let F:=fun i:ℕ=>shockSpatialLayer ε z ζ j (i+15) 0
    Summable F ∧ ‖∑' i,F i‖≤2/10^8 := by
  intro F
  have cmp:=shot_uniform_jet_tail j hj
  have H:=shock_series_derivative_tail 16 j (by decide) 1.01 (by norm_num) F (by
    intro i
    have H:=shock_series_spatial_mode_bound ε z ζ j (i+15) 0 cap initial
    simp only [mul_zero,Real.exp_zero,mul_one] at H
    apply H.trans
    have fee:=mul_le_mul_of_nonneg_right (mass (i+15)) (show (0:ℝ)≤(1.01*((i+15:ℕ)+1:ℝ))^j by positivity)
    apply fee.trans_eq
    rw [show 16+i-1=i+15 by omega];push_cast;ring) cmp.1
  exact ⟨H.1,H.2.trans (by simpa using cmp.2.2.1)⟩
theorem shot_diff_tail16 (ε : ℝ) (z ζ η : ℂ) (j : ℕ) (hj : j=0 ∨ j=2)
    (cap : ‖z‖≤1.01) (initial : ‖ζ‖≤1/2) (unit : ‖η‖≤1)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) :
    let F:=fun i:ℕ=>shockShotDerivative ε z ζ η j (i+15)
    Summable F ∧ ‖∑' i,F i‖≤1/10^6 := by
  intro F
  have cmp:=shot_uniform_jet_tail j hj
  have H:=shock_series_shooting_derivative_tail ε z ζ η 16 j cap initial unit mass (by decide) cmp.2.1
  change Summable _ ∧ _ at H
  have add (i : ℕ) : 16+i-1=i+15 := by omega
  simp only [add] at H
  exact ⟨H.1,H.2.trans (by simpa using cmp.2.2.2)⟩
end KS.Stability