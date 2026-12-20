module

public import KS.Fourier.L1Fourier

/-!
# Actual L² Fourier multipliers and spatial distribution derivatives

All distributions are Mathlib tempered distributions, with bilinear Schwartz
test integrals. Frequency relations are a.e. relations on actual L² classes.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap FourierTransform Filter LineDeriv
open scoped NNReal ENNReal

namespace KS

theorem integrable_schwartz_mul_L2 (φ : Schwartz) (f : L2) :
    Integrable (fun x : ℝ => φ x * f x) volume :=
  (φ.memLp 2 volume).integrable_mul (Lp.memLp f)

theorem distribution_frequency_mul (G₀ G₁ : L2)
    (hG : (G₁ : ℝ → ℂ) =ᵐ[volume]
      fun ω => (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * G₀ ω) :
    (2 * (Real.pi : ℂ) * Complex.I) •
      TemperedDistribution.smulLeftCLM ℂ Complex.ofReal (G₀ : 𝓢'(ℝ, ℂ)) =
        (G₁ : 𝓢'(ℝ, ℂ)) := by
  ext φ
  simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply,
    SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hG] with ω hω
  simp only [hω, mul_assoc, mul_left_comm, mul_comm]

theorem integrable_frequency_schwartz_mul_L2 (φ : Schwartz) (f : L2) :
    Integrable (fun x : ℝ => (x : ℂ) * φ x * f x) volume := by
  simpa only [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
    smul_eq_mul] using
    integrable_schwartz_mul_L2 (SchwartzMap.smulLeftCLM ℂ Complex.ofReal φ) f

theorem fourierL2_symm_toTemperedDistribution (G : L2) :
    (fourierL2.symm G : 𝓢'(ℝ, ℂ)) = 𝓕⁻ (G : 𝓢'(ℝ, ℂ)) := by
  simpa only [fourierL2] using! (Lp.fourierInv_toTemperedDistribution_eq G).symm

theorem distribution_derivative_fourierL2_symm (G₀ G₁ : L2)
    (hG : (G₁ : ℝ → ℂ) =ᵐ[volume]
      fun ω => (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * G₀ ω) :
    ∂_{(1 : ℝ)} (fourierL2.symm G₀ : 𝓢'(ℝ, ℂ)) = (fourierL2.symm G₁ : 𝓢'(ℝ, ℂ)) := by
  rw [fourierL2_symm_toTemperedDistribution, TemperedDistribution.lineDerivOp_fourierInv_eq]
  simpa [fourierL2_symm_toTemperedDistribution] using
    congrArg (fun U : 𝓢'(ℝ, ℂ) => 𝓕⁻ U) (distribution_frequency_mul G₀ G₁ hG)

theorem distribution_derivative_apply (f : L2) (φ : Schwartz) :
    (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) φ =
      -(∫ x : ℝ, schwartzDerivative 1 φ x * f x) := by
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    neg_apply, smul_eq_mul, neg_mul, integral_neg, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    fderiv_apply_one_eq_deriv, schwartzDerivative, SchwartzMap.derivCLM_apply]

end KS
