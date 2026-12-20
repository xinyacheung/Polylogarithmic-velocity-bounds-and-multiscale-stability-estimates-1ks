import KS.Stability.Localization.QuarticShellConvolution
import KS.Stability.PhysicalSpace.GalileanFrame

open MeasureTheory Set Filter
open scoped FourierTransform Topology ContDiff

namespace KS.Stability

/-- Localization for a multiplier of a true cutoff derivative. The
ambient function may be large anywhere outside the cutoff interval.
In the center no derivative of it is used. -/
theorem localQuartic_cutoff_shell_rate (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hone : ∀ x ∈ Ioo (-1 : ℝ) 1, χ x = 1)
    (hzero : ∀ x ∉ Icc (-2 : ℝ) 2, χ x = 0)
    (m j : ℕ) (hm₀ : 0 < m) (hm : m ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ (v : ℝ → ℝ), Continuous v → (∀ y ∈ Icc (-2 : ℝ) 2, |v y| ≤ 1) →
      ∀ x ∈ Icc (-(1/2) : ℝ) (1/2 : ℝ),
        let K := 𝓕⁻ (localQuarticMultiplier j ε τ)
        let f := fun y : ℝ => ((iteratedDeriv m χ y*v y : ℝ) : ℂ)
        Integrable (fun y => K (x-y)*f y) ∧ ‖∫ y,K (x-y)*f y‖ ≤ C := by
  let I := Icc (-2 : ℝ) 2
  have hc : Continuous (iteratedDeriv m χ) := hχ.continuous_iteratedDeriv m (by exact_mod_cast hm)
  obtain ⟨B,hB⟩ := (isCompact_Icc.image hc.abs).bddAbove
  let N := max B 0
  have hN : 0 ≤ N := le_max_right _ _
  have hb (y : ℝ) (hy : y ∈ I) : |iteratedDeriv m χ y| ≤ N :=
    (hB (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  have he (y : ℝ) (hy : y ∉ I) : iteratedDeriv m χ y = 0 := by
    have H₀ : ∀ᶠ z in 𝓝 y, z ∈ Iᶜ := isClosed_Icc.isOpen_compl.mem_nhds hy
    have H : χ =ᶠ[𝓝 y] fun _ : ℝ => 0 := H₀.mono fun z hz => hzero z hz
    rw [H.iteratedDeriv_eq,iteratedDeriv_fun_const_zero]
  have ho (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : iteratedDeriv m χ y = 0 := by
    have H₀ : ∀ᶠ z in 𝓝 y, z ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds hy.1 hy.2
    have H : χ =ᶠ[𝓝 y] fun _ : ℝ => 1 := H₀.mono fun z hz => hone z hz
    rw [H.iteratedDeriv_eq,iteratedDeriv_const,ite_eq_right hm₀.ne']
  obtain ⟨C,hC,H⟩ := localQuartic_shell_convolution j (j+1) le_rfl
  refine ⟨(C/(1/2 : ℝ)^(j+1))*(4*N),by positivity,?_⟩
  intro ε hε τ hτ v hv hAmp x hx
  dsimp only
  let f := fun y : ℝ => ((iteratedDeriv m χ y*v y : ℝ) : ℂ)
  have hfcont : Continuous f := Complex.continuous_ofReal.comp (hc.mul hv)
  have hdom : Integrable (I.indicator (fun _ : ℝ => N)) := by
    rw [integrable_indicator_iff isClosed_Icc.measurableSet]
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hd (y : ℝ) : ‖f y‖ ≤ I.indicator (fun _ : ℝ => N) y := by
    by_cases hy : y ∈ I
    · rw [indicator_of_mem hy]
      dsimp only [f]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (hb y hy) (hAmp y hy) (abs_nonneg _) hN).trans_eq (mul_one N)
    · rw [indicator_of_notMem hy]
      simp only [f,he y hy,zero_mul,Complex.ofReal_zero,norm_zero,le_refl]
  have hf : Integrable f := hdom.mono' hfcont.aestronglyMeasurable (Eventually.of_forall hd)
  have hm₁ : (∫ y,‖f y‖) ≤ 4*N := by
    have h := integral_mono hf.norm hdom hd
    rw [integral_indicator isClosed_Icc.measurableSet] at h
    norm_num [I,integral_const,Real.volume_Icc,smul_eq_mul] at h
    exact h
  have hs : ∀ᵐ y ∂volume, f y ≠ 0 → (1/2 : ℝ) ≤ |x-y| := by
    apply Eventually.of_forall
    intro y hy
    have hz : y ∉ Ioo (-1 : ℝ) 1 := fun hz => hy (by simp only [f,ho y hz,zero_mul,Complex.ofReal_zero])
    rcases not_and_or.mp hz with hz|hz
    · have h₀ : 0 ≤ x-y := by linarith only [hx.1,le_of_not_gt hz]
      rw [abs_of_nonneg h₀]
      linarith only [hx.1,le_of_not_gt hz]
    · have h₀ : x-y ≤ 0 := by linarith only [hx.2,le_of_not_gt hz]
      rw [abs_of_nonpos h₀]
      linarith only [hx.2,le_of_not_gt hz]
  obtain ⟨hi,h⟩ := H ε hε τ hτ (1/2) (by norm_num) f hf x hs
  refine ⟨hi,h.trans ?_⟩
  have e : j+1-j-1 = 0 := by omega
  rw [e,pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_left hm₁ (by positivity)


end KS.Stability
