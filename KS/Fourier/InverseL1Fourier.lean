module

public import KS.Foundations.L2Distribution
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.FunProp

/-! # The actual inverse L¹ Fourier transform and its L² compatibility -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter
open scoped ENNReal BoundedContinuousFunction

namespace KS

def fourierInvL1 : L1 →L[ℂ] (ℝ →ᵇ ℂ) := Real.Lp.fourierTransformInvCLM ℝ ℂ

theorem fourierInvL1_apply (f : L1) (x : ℝ) :
    fourierInvL1 f x = 𝓕⁻ (f : ℝ → ℂ) x := by
  rw [fourierInvL1, Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]

theorem norm_fourierInvL1_le (f : L1) : ‖fourierInvL1 f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => by
    rw [fourierInvL1_apply, Real.fourierInv_eq_fourier_neg, ← fourierL1_apply]
    exact norm_fourierL1_apply_le f (-x)

theorem integral_schwartz_mul_fourierInvL2 (f : L2) (φ : Schwartz) :
    (∫ x : ℝ, φ x * fourierL2.symm f x) = ∫ x : ℝ, (𝓕⁻ φ : Schwartz) x * f x := by
  simpa only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    using congrArg (fun u : 𝓢'(ℝ, ℂ) => u φ) (fourierL2_symm_toTemperedDistribution f)

theorem integral_schwartz_mul_fourierInvL1 (f : L1) (φ : Schwartz) :
    (∫ x : ℝ, φ x * fourierInvL1 f x) = ∫ x : ℝ, (𝓕⁻ φ : Schwartz) x * f x := by
  have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    apply LinearMap.ext₂
    intro x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have hφ (x : ℝ) : (𝓕⁻ φ : Schwartz) x =
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) (φ : ℝ → ℂ) x :=
    congrFun (SchwartzMap.fourierInv_coe φ) x
  simp only [fourierInvL1_apply, hφ]
  change (∫ x : ℝ, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
    (-innerₗ ℝ) (f : ℝ → ℂ) x) = _
  simpa only [smul_eq_mul, hflip] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner.neg φ.integrable
      (MeasureTheory.L1.integrable_coeFn f)).symm

theorem coeFn_fourierInvL1_eq_fourierInvL2 (f₁ : L1) (f₂ : L2)
    (hf : (f₁ : ℝ → ℂ) =ᵐ[volume] f₂) :
    (fourierInvL1 f₁ : ℝ → ℂ) =ᵐ[volume] fourierL2.symm f₂ := by
  apply ae_eq_of_integral_contDiff_smul_eq (fourierInvL1 f₁).continuous.locallyIntegrable
    ((Lp.memLp (fourierL2.symm f₂)).locallyIntegrable one_le_two)
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg' : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : Schwartz := hc'.toSchwartzMap hg'
  suffices h : (∫ x : ℝ, φ x * fourierInvL1 f₁ x) = ∫ x : ℝ, φ x * fourierL2.symm f₂ x by
    simpa [φ] using h
  rw [integral_schwartz_mul_fourierInvL1, integral_schwartz_mul_fourierInvL2]
  exact integral_congr_ae (hf.mono (fun x hx => congrArg (fun z : ℂ => (𝓕⁻ φ : Schwartz) x * z) hx))

theorem hasDerivAt_fourierInv_complex {f : ℝ → ℂ}
    (hf : Integrable f volume) (hm : Integrable (fun ω : ℝ => ω • f ω) volume) (x : ℝ) :
    HasDerivAt (𝓕⁻ f) (𝓕⁻ (fun ω : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * f ω) x) x := by
  have h := (Real.hasDerivAt_fourier hf hm (-x)).scomp x (hasDerivAt_neg' x)
  have hfun : 𝓕 f ∘ (Neg.neg : ℝ → ℝ) = 𝓕⁻ f :=
    funext fun y => (Real.fourierInv_eq_fourier_neg f y).symm
  have hsign : (fun ω : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) • f ω) =
      -(fun ω : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * f ω) := by
    funext ω
    simp only [smul_eq_mul, Pi.neg_apply, neg_mul]
  have hneg (g : ℝ → ℂ) : 𝓕⁻ (-g) x = -(𝓕⁻ g x) := by
    simp only [Real.fourierInv_eq, Pi.neg_apply, smul_neg, integral_neg]
  simpa only [hfun, ← Real.fourierInv_eq_fourier_neg, hsign, hneg, neg_one_smul, neg_neg] using h

end KS
