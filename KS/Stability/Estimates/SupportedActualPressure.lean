import KS.Stability.PhysicalSpace.PressureBounds
import KS.Stability.Estimates.SupportedIntegratedPressure

open Set Filter MeasureTheory
open scoped ENNReal

namespace KS.Stability

/-- On the real background, the cost of the common linear forcing only uses a
bound for weighted compression. Derivative bounds are recovered from W34. -/
theorem supported_actual_pressure (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ)

    (Y : ℝ → ℝ) (hz : ∀ᵐ x ∂volume,(Y x≠0 ∨ deriv Y x≠0) → |θ*deriv (physicalKSHeightSlope φ hφ t) x|≤z) (hY : Differentiable ℝ Y) (h₂ : ∀ᵐ x ∂volume, DifferentiableAt ℝ (deriv Y) x)
    (ha : ∀ a c, AbsolutelyContinuousOnInterval Y a c)
    (ha₁ : ∀ a c, AbsolutelyContinuousOnInterval (deriv Y) a c)
    (h₀ : MemLp Y 2 volume) (h₁ : MemLp (deriv Y) 2 volume)
    (hD : MemLp (deriv (deriv Y)) 2 volume) :
    -(θ/2)*(∫ x, physicalKSHeightLinearTerm φ hφ t x*(Y x)^2) ≤
      (∫ x, (deriv (deriv Y) x)^2)/16 + (1+65*z^2)/4*(∫ x, (Y x)^2) := by
  let q := deriv (physicalKSHeightSlope φ hφ t)
  obtain ⟨hq,he⟩ := physical_linear_pressure φ hφ ht
  obtain ⟨hqb,hqb₁,hqb₂⟩ := physical_pressure_memLp φ hφ ht
  have H := supported_integrated_pressure q Y θ z hq (hz.mono fun _ h hy => abs_le.mp (h hy))
    hY h₂ ha ha₁ hqb hqb₁ hqb₂ h₀ h₁ hD
  have hsq := (memLp_two_iff_integrable_sq h₀.aestronglyMeasurable).mp h₀
  have hi (g : ℝ → ℝ) (hg : MemLp g ∞ volume) : Integrable (fun x => g x*(Y x)^2) volume :=
    memLp_one_iff_integrable.mp (hg.fun_mul (memLp_one_iff_integrable.mpr hsq))
  have hiq := hi q hqb
  have hiD := hi (deriv (deriv q)) hqb₂
  have heq : (fun x => physicalKSHeightLinearTerm φ hφ t x*(Y x)^2) =
      fun x => -(deriv (deriv q) x*(Y x)^2 + q x*(Y x)^2) := by
    funext x
    rw [he x]
    dsimp only [q]
    ring
  rw [heq, integral_neg, integral_add hiD hiq]
  linarith only [H]

end KS.Stability
