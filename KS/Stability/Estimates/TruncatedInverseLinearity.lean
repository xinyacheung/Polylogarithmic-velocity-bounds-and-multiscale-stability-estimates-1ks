import KS.Stability.Estimates.CompactCutoffSourceIntegrable
import KS.Stability.Localization.TruncatedModalJets

open MeasureTheory Set Filter
open scoped FourierTransform BigOperators

namespace KS.Stability

/-- At fixed positive age the input may be rough away from the cutoff:
the Fourier integrability required to invert the product follows from
the integrable symbol and the compact input. -/
theorem localQuartic_integrable_symbol_fourier
    {ε τ : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (j : ℕ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun ξ => localQuarticMultiplier j ε τ ξ * 𝓕 f ξ) := by
  obtain ⟨B,hBI,hB⟩ := localQuartic_positive_age_frequency_majorant j hτ.1
  have hn : Continuous (fun x : ℝ =>
      Real.exp (-τ*((2*Real.pi*x)^4-ε*(2*Real.pi*x)^2))) := by fun_prop
  have hc : Continuous (fun x : ℝ => ((((2*Real.pi*x : ℝ) : ℂ)*Complex.I)^j)) := by fun_prop
  have hm : Continuous (localQuarticMultiplier j ε τ) :=
    hc.mul (Complex.continuous_ofReal.comp hn)
  have hCf : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply (hBI.mul_const (∫ x,‖f x‖)).mono' (hm.mul hCf).aestronglyMeasurable
  apply Eventually.of_forall
  intro ξ
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul ((hB ξ).2 ε hε τ ⟨le_rfl,hτ.2⟩)
    (Real.norm_fourier_le_integral_norm f ξ) (norm_nonneg _) (hB ξ).1

theorem inverseFourier_add_of_L1 {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕⁻ (fun ξ => f ξ+g ξ) x = 𝓕⁻ f x + 𝓕⁻ g x := by
  let c := fun ξ : ℝ => Complex.exp ((↑(2*Real.pi*(ξ*x)) : ℂ)*Complex.I)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hn (ξ : ℝ) : ‖c ξ‖ = 1 := by
    dsimp only [c]
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    simp
  have hrep (z : ℝ → ℂ) : 𝓕⁻ z x = ∫ ξ,c ξ*z ξ := by
    rw [Real.fourierInv_eq']
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp only [c,Real.inner_apply,smul_eq_mul]
  have hi {z : ℝ → ℂ} (hz : Integrable z) : Integrable (fun ξ => c ξ*z ξ) := by
    apply hz.norm.mono' (hc.aestronglyMeasurable.mul hz.aestronglyMeasurable)
    exact Eventually.of_forall fun y => by simp only [Pi.mul_apply,norm_mul,hn,one_mul,le_refl]
  simp_rw [hrep,mul_add]
  exact integral_add (hi hf) (hi hg)


end KS.Stability
