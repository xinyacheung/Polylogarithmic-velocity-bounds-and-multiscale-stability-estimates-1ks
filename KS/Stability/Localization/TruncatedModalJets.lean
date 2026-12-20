import KS.Stability.Localization.QuarticKernelTail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped FourierTransform BigOperators

namespace KS.Stability

/-- Exact symbol algebra for the real finite-age local operator. The
first index contributes only a spatial derivative. -/
theorem localQuarticMultiplier_mul (j k : ℕ) (ε h t ξ : ℝ) :
    localQuarticMultiplier j ε h ξ*localQuarticMultiplier k ε t ξ =
      localQuarticMultiplier (j+k) ε (h+t) ξ := by
  unfold localQuarticMultiplier
  rw [pow_add]
  have e : -(h+t)*((2*Real.pi*ξ)^4-ε*(2*Real.pi*ξ)^2) =
      -h*((2*Real.pi*ξ)^4-ε*(2*Real.pi*ξ)^2) +
      (-t)*((2*Real.pi*ξ)^4-ε*(2*Real.pi*ξ)^2) := by ring
  rw [e,Real.exp_add]
  simp only [Complex.ofReal_mul]
  ring

/-- Keep strictly positive age on every term before Fourier inversion.
This allows estimating the separated shell after inverting instead
of paying a singular whole-space high-derivative time kernel. -/
theorem localQuartic_truncated_modal_jets (ε a b δ ξ : ℝ) (j : ℕ)
    (w : ℝ → ℂ) (G : Fin 4 → ℝ → ℂ)
    (hModal : w (b-δ) = localQuarticMultiplier 0 ε (b-δ-a) ξ*w a +
       ∫ t in a..(b-δ), ∑ i : Fin 4, localQuarticMultiplier i.val ε (b-δ-t) ξ*G i t) :
    localQuarticMultiplier j ε δ ξ*w (b-δ) =
      localQuarticMultiplier j ε (b-a) ξ*w a +
        ∫ t in a..(b-δ), ∑ i : Fin 4, localQuarticMultiplier (j+i.val) ε (b-t) ξ*G i t := by
  rw [hModal,mul_add,←mul_assoc,localQuarticMultiplier_mul,add_zero,
    show δ+(b-δ-a)=b-a by ring,←intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←mul_assoc,localQuarticMultiplier_mul,show δ+(b-δ-t)=b-t by ring]


end KS.Stability
