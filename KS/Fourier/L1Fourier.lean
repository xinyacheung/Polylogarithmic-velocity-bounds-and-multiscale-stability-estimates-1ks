module

public import KS.Semigroup.RealEvolution
import Mathlib.Tactic.FunProp

/-!
# The actual L¹ Fourier transform and its compatibility with L² Fourier

The L¹ transform has bounded continuous values. Compatibility with the existing
L² transform is proved through Schwartz test integrals and local integrability.
-/

@[expose] public section
noncomputable section

open MeasureTheory SchwartzMap FourierTransform Filter
open scoped NNReal ENNReal BoundedContinuousFunction

namespace KS

abbrev L1 : Type := Lp (α := ℝ) ℂ 1 volume

def fourierL1 : L1 →L[ℂ] (ℝ →ᵇ ℂ) := Real.Lp.fourierTransformCLM ℝ ℂ

theorem fourierL1_apply (f : L1) (ω : ℝ) :
    fourierL1 f ω = 𝓕 (f : ℝ → ℂ) ω := rfl

theorem integral_schwartz_mul_fourierL2 (f : L2) (φ : Schwartz) :
    (∫ x : ℝ, φ x * fourierL2 f x) = ∫ x : ℝ, (𝓕 φ : Schwartz) x * f x := by
  have h := (congrArg (fun u : 𝓢'(ℝ, ℂ) => u φ) (Lp.fourier_toTemperedDistribution_eq f)).symm
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  simpa only [fourierL2, Lp.instFourierTransform, FourierTransform.fourier] using h

theorem integral_schwartz_mul_fourierL1 (f : L1) (φ : Schwartz) :
    (∫ x : ℝ, φ x * fourierL1 f x) = ∫ x : ℝ, (𝓕 φ : Schwartz) x * f x := by
  simpa only [fourierL1_apply, ← SchwartzMap.fourier_coe, smul_eq_mul, flip_innerₗ] using!
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner φ.integrable
      (MeasureTheory.L1.integrable_coeFn f)).symm

/-- Compatibility of the actual L¹ integral transform and the actual L² isometry. -/
theorem coeFn_fourierL1_eq_fourierL2 (f₁ : L1) (f₂ : L2)
    (hf : (f₁ : ℝ → ℂ) =ᵐ[volume] f₂) :
    (fourierL1 f₁ : ℝ → ℂ) =ᵐ[volume] fourierL2 f₂ := by
  apply ae_eq_of_integral_contDiff_smul_eq (fourierL1 f₁).continuous.locallyIntegrable
    ((Lp.memLp (fourierL2 f₂)).locallyIntegrable one_le_two)
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg' : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : Schwartz := hc'.toSchwartzMap hg'
  suffices h : (∫ x : ℝ, φ x * fourierL1 f₁ x) = ∫ x : ℝ, φ x * fourierL2 f₂ x by
    simpa [φ] using h
  rw [integral_schwartz_mul_fourierL1, integral_schwartz_mul_fourierL2]
  exact integral_congr_ae (hf.mono (fun x hx => congrArg (fun z : ℂ => (𝓕 φ : Schwartz) x * z) hx))

theorem norm_fourierL1_apply_le (f : L1) (ω : ℝ) : ‖fourierL1 f ω‖ ≤ ‖f‖ := by
  simpa only [fourierL1_apply, ← MeasureTheory.L1.norm_eq_integral_norm f] using
    Real.norm_fourier_le_integral_norm (f : ℝ → ℂ) ω

theorem norm_fourierL1_le (f : L1) : ‖fourierL1 f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (norm_fourierL1_apply_le f)

theorem fourierL1_toLp (φ : Schwartz) :
    (fourierL1 (φ.toLp 1 volume) : ℝ → ℂ) = (𝓕 φ : Schwartz) := by
  simpa only [fourierL1, Real.Lp.fourierTransformCLM_apply, SchwartzMap.toLp,
    SchwartzMap.fourier_coe] using Real.fourierTransform_toLp (φ.memLp 1 volume)

end KS
