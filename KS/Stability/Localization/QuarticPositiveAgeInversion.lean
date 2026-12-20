import KS.Stability.Localization.QuarticKernelL1
import KS.Stability.Estimates.NaturalQuarticConvolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set Filter
open scoped FourierTransform Convolution

namespace KS.Stability

/-- At every strictly positive terminal regularization age there is
one integrable frequency majorant for the entire truncated window. -/
theorem localQuartic_positive_age_frequency_majorant (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ x, 0 ≤ B x ∧
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc δ 1, ‖localQuarticMultiplier j ε τ x‖ ≤ B x := by
  let a := 2*Real.pi
  let D := (a^2+1)^2/(4*δ*a^4)
  let B := fun x : ℝ => a^j*Real.exp D*(|x|^j*Real.exp (-(x^2)))
  have ha : 0 < a := by dsimp [a]; positivity
  have h0 : Integrable (fun x : ℝ => x^j*Real.exp (-(x^2))) := by
    simpa only [neg_mul,one_mul,Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
        (show (-1 : ℝ) < (↑j : ℝ) from (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg j))
  have hI : Integrable (fun x : ℝ => |x|^j*Real.exp (-(x^2))) := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)] using h0.norm
  refine ⟨B,hI.const_mul _,?_⟩
  intro x
  refine ⟨by dsimp [B]; positivity,?_⟩
  intro ε hε τ hτ
  have hc : 0 < δ*a^4 := by positivity
  have he : -τ*((a*x)^4-ε*(a*x)^2) ≤ D-x^2 := by
    have H₄ := mul_le_mul_of_nonneg_right hτ.1 (pow_nonneg (sq_nonneg (a*x)) 2)
    have H₂ := mul_le_mul_of_nonneg_right
      (show τ*ε ≤ 1 by simpa using mul_le_mul hτ.2 hε.2 hε.1 zero_le_one) (sq_nonneg (a*x))
    have hSq : (a^2+1)*x^2-δ*a^4*x^4 ≤ D := by
      apply (le_div_iff₀ (by positivity : 0 < 4*δ*a^4)).mpr
      nlinarith only [sq_nonneg (2*δ*a^4*x^2-(a^2+1))]
    nlinarith only [H₄,H₂,hSq]
  have hE := Real.exp_le_exp.mpr he
  rw [Real.exp_sub,div_eq_mul_inv,← Real.exp_neg] at hE
  change ‖localQuarticMultiplier j ε τ x‖ ≤ a^j*Real.exp D*(|x|^j*Real.exp (-(x^2)))
  unfold localQuarticMultiplier
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_I, mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  change |a*x|^j*Real.exp (-τ*((a*x)^4-ε*(a*x)^2)) ≤ _
  rw [abs_mul,abs_of_pos ha,mul_pow]
  exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by ring)

/-- Pointwise spatial inversion of an actual normalized local
multiplier at strictly positive age. It is the same convolution
kernel used in both the inner and shell estimates. -/
theorem localQuartic_fourier_inversion_pointwise (j : ℕ) {ε τ : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (f : ℝ → ℂ) (hf : Integrable f) (hc : Continuous f)
    (A : ℝ) (hA : 0 ≤ A) (hAf : ∀ x, ‖f x‖ ≤ A) (x : ℝ) :
    𝓕⁻ (fun ξ => localQuarticMultiplier j ε τ ξ*𝓕 f ξ) x =
      ∫ y, 𝓕⁻ (localQuarticMultiplier j ε τ) (x-y)*f y := by
  let m := localQuarticMultiplier j ε τ
  let K := 𝓕⁻ m
  let U := K ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  have hm : Continuous m := by
    have h₀ : Continuous (fun x : ℝ =>
        Real.exp (-τ*((2*Real.pi*x)^4-ε*(2*Real.pi*x)^2))) := by fun_prop
    have h₁ : Continuous (fun x : ℝ => ((((2*Real.pi*x : ℝ) : ℂ)*Complex.I)^j)) := by fun_prop
    exact h₁.mul (Complex.continuous_ofReal.comp h₀)
  obtain ⟨B,hBI,hB⟩ := localQuartic_positive_age_frequency_majorant j hτ.1
  have hmi : Integrable m := hBI.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => (hB x).2 ε hε τ ⟨le_rfl,hτ.2⟩)
  obtain ⟨_,_,HK⟩ := localQuartic_kernel_integrable j
  have hK : Integrable K := (HK ε hε τ hτ).1
  obtain ⟨hU,hEq,_⟩ := inverseFourier_bounded_convolution m f hm hmi hK hf A hA hAf
  have hUc : Continuous U :=
    BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
      ⟨A,fun _ ⟨y,hy⟩ => hy ▸ hAf y⟩ hK hc
  have him : Integrable (𝓕 U) := by
    rw [hEq]
    let B₀ := ∫ y, ‖f y‖
    have hCf : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
    apply (hmi.norm.mul_const B₀).mono' (hm.mul hCf).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm f y) (norm_nonneg _)
  change 𝓕⁻ (fun ξ => m ξ*𝓕 f ξ) x = _
  rw [← hEq,hUc.fourierInv_fourier_eq hU him]
  change (∫ y,K y*f (x-y)) = _
  have e := (volume.measurePreserving_sub_left x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding (fun y => K y*f (x-y))
  simpa only [Function.comp_def,sub_sub_cancel] using e.symm


end KS.Stability
