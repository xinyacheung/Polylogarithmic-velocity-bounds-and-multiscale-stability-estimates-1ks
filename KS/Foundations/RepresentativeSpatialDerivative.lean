module

public import KS.Foundations.H1Representatives
import Mathlib.Tactic.NormNum

/-! # Spatial derivatives of the physical bounded continuous representatives -/

@[expose] public section
noncomputable section
open MeasureTheory Filter FourierTransform

namespace KS

/-- A second integrable spectrum supplying the first frequency moment gives the
everywhere derivative of the inverse transform of the original spectrum. -/
theorem hasDerivAt_fourierInvL1_of_frequency_moment (F G : L1)
    (hFG : (G : ℝ → ℂ) =ᵐ[volume] fun ω =>
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * F ω) (x : ℝ) :
    HasDerivAt (fourierInvL1 F : ℝ → ℂ) (fourierInvL1 G x) x := by
  let k : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hm : Integrable (fun ω : ℝ => ω • F ω) volume := by
    apply ((MeasureTheory.L1.integrable_coeFn G).const_mul k⁻¹).congr
    filter_upwards [hFG] with ω hω
    rw [hω, RCLike.real_smul_eq_coe_mul]
    change k⁻¹ * (k * (ω : ℂ) * F ω) = _
    simp only [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    rfl
  have hF : (fourierInvL1 F : ℝ → ℂ) = 𝓕⁻ (F : ℝ → ℂ) :=
    funext (fourierInvL1_apply F)
  rw [hF, fourierInvL1_apply, Real.fourierInv_congr_ae hFG x]
  exact hasDerivAt_fourierInv_complex (MeasureTheory.L1.integrable_coeFn F) hm x

theorem hasDerivAt_h1Representative_of_h2ToL2_eq_h1D1 (A : H1) (U : H2)
    (hU : h2ToL2 U = h1D1 A) (x : ℝ) :
    HasDerivAt (h1Representative A : ℝ → ℂ) (h2Representative0 U x) x := by
  refine hasDerivAt_fourierInvL1_of_frequency_moment (h1FrequencyL1 A)
    (h2FrequencyL1 h2RhoL2 U) ?_ x
  have hρ := h2FrequencyL1_rho_ae U
  rw [hU] at hρ
  filter_upwards [h1FrequencyL1_ae A, hρ, coeFn_fourierL2_h1D1 A] with ω hF hG hD
  rw [hG, hD, hF]

theorem hasDerivAt_h2Representative1_of_h2ToL2_eq_h2D2 (U V : H2)
    (hV : h2ToL2 V = h2D2 U) (x : ℝ) :
    HasDerivAt (h2Representative1 U : ℝ → ℂ) (h2Representative0 V x) x := by
  refine hasDerivAt_fourierInvL1_of_frequency_moment (h2FrequencyL1 h2Q1L2 U)
    (h2FrequencyL1 h2RhoL2 V) ?_ x
  have hρ := h2FrequencyL1_rho_ae V
  rw [hV] at hρ
  filter_upwards [h2FrequencyL1_q1_ae U, hρ, coeFn_fourierL2_h2D2_from_D1 U] with ω hF hG hD
  rw [hG, hD, hF]

end KS
