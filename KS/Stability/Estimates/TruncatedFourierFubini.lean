import KS.Stability.Localization.QuarticPositiveAgeInversion
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped FourierTransform

namespace KS.Stability

/-- At fixed strictly positive cutoff age the finite Duhamel time
integral can be inverted before the terminal limit. -/
theorem inverseFourier_intervalIntegral_of_integrable {H : ℝ → ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (x : ℝ)
    (hH : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod volume)) :
    𝓕⁻ (fun ξ => ∫ t in a..b,H t ξ) x = ∫ t in a..b, 𝓕⁻ (H t) x := by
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
  simp_rw [hrep,intervalIntegral.integral_of_le hab,←integral_const_mul]
  have hI : Integrable (Function.uncurry (fun t ξ => c ξ*H t ξ))
      ((volume.restrict (Ioc a b)).prod volume) := by
    apply hH.norm.mono'
      ((hc.comp continuous_snd).aestronglyMeasurable.mul hH.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by simp only [Pi.mul_apply,Function.comp_apply,Function.uncurry,norm_mul,hn,one_mul,le_refl]
  exact (integral_integral_swap hI).symm


end KS.Stability
