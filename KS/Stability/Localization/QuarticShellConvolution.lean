import KS.Stability.Localization.QuarticKernelTail
import KS.Mathlib.FourierConvolution

open MeasureTheory Set Filter
open scoped FourierTransform Convolution

namespace KS.Stability

/-- At separated input and output points the exact local quartic kernel
allows up to seven differentiated shell terms without a singular
positive-age bound. No derivatives of the shell input enter this rate. -/
theorem localQuartic_shell_convolution
    (j n : ℕ) (hjn : j+1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ δ > 0, ∀ (f : ℝ → ℂ), Integrable f → ∀ x : ℝ,
      (∀ᵐ y ∂volume, f y ≠ 0 → δ ≤ |x-y|) →
      let K := 𝓕⁻ (localQuarticMultiplier j ε τ)
      Integrable (fun y => K (x-y)*f y) ∧
        ‖∫ y,K (x-y)*f y‖ ≤ C*(τ^(1/4 : ℝ))^(n-j-1)/δ^n*(∫ y,‖f y‖) := by
  obtain ⟨C,hC,H⟩ := localQuartic_kernel_off_diagonal j n hjn
  refine ⟨C,hC,?_⟩
  intro ε hε τ hτ δ hδ f hf x hfShell
  dsimp only
  let K := 𝓕⁻ (localQuarticMultiplier j ε τ)
  let B := C*(τ^(1/4 : ℝ))^(n-j-1)/δ^n
  have hτ₀ : 0 < τ := hτ.1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let r := τ^(1/4 : ℝ)
  let a := 2*Real.pi*r
  let g := naturalQuarticAngularMultiplier j (ε*r^2)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ.1 _
  have hr₁ : r ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2 (by norm_num)
  have hg : Integrable g := by
    obtain ⟨_,_,HG⟩ := naturalQuartic_frequency_all_orders_L1 j 0
    have hr₂ : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le hr₁ 2
    have hb : ε*r^2 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hε.1 (sq_nonneg _),
      by simpa using mul_le_mul hε.2 hr₂ (sq_nonneg _) zero_le_one⟩
    simpa only [g,iteratedDeriv_zero] using (HG (ε*r^2) hb).1
  have Kc : Continuous K := by
    have hc : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
    have hc' : Continuous (𝓕⁻ g) := by
      rw [show 𝓕⁻ g = (𝓕 g) ∘ (fun z : ℝ => -z) from funext (Real.fourierInv_eq_fourier_neg g)]
      exact hc.comp continuous_neg
    have he (y : ℝ) : K y = ((r⁻¹ : ℝ) : ℂ)^j*(a⁻¹ • 𝓕⁻ g (y/a)) :=
      localQuartic_kernel_scale j ε τ y hτ.1
    rw [funext he]
    exact continuous_const.mul ((hc'.comp (continuous_id.div_const a)).const_smul (a⁻¹))
  have hpoint : ∀ᵐ y ∂volume, ‖K (x-y)*f y‖ ≤ B*‖f y‖ := by
    filter_upwards [hfShell] with y hy
    by_cases h : f y = 0
    · simp [h]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (H ε hε τ hτ δ hδ (x-y) (hy h)) (norm_nonneg _)
  have hI : Integrable (fun y => K (x-y)*f y) :=
    (hf.norm.const_mul B).mono' ((Kc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) hpoint
  refine ⟨hI,(norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hI.norm (hf.norm.const_mul B) hpoint


end KS.Stability
