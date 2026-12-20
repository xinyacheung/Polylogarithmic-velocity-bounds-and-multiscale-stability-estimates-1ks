import KS.Stability.PhysicalSpace.ActualMovingCutoffEquation
import KS.Stability.PhysicalSpace.ActualMovingLayeredSignedTimeTrace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- Identify the exact source slot of the signed moving time trace
with the same cutoff PDE. The observer speed has already combined
with the physical drift, while both real cutoff errors remain. -/
theorem IsPhysicalLinearizedHeight.moving_signed_trace_source
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (p s₀ x t : ℝ) (ht : t ∈ Ioo (s : ℝ) ((s : ℝ)+(T : ℝ))) :
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let y := fun τ => x+p*(τ-s₀)
    let J := χ x*((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ (y t)) (t-s)).re+
      p*deriv (V t) (y t))
    let Vₚ := fun y => V t (y+p*(t-s₀))
    let W := fun y => χ y*Vₚ y
    let U := physicalKSHeightSlope φ hφ t
    let Uₚ := fun y => U (y+p*(t-s₀))-p
    let τ : TimeInterval T := ⟨t-(s : ℝ),by linarith only [ht.1],by linarith only [ht.2]⟩
    let z := fun w => ((h1D1 (P τ)) w).re
    J = -iteratedDeriv 4 W x-iteratedDeriv 2 W x-Uₚ x*deriv W x+
      (χ x*centeredLinearizedHeightDriftError ρ U z (y t)+linearizedHeightCutoffSource χ Vₚ Uₚ x) := by
  dsimp only
  exact ((hP.hasDerivAt_moving_regularized_value φ hφ s T P₀ P ρ hcρ p s₀ x t ht).const_mul (χ x)).unique
    (hP.hasDerivAt_moving_cutoff_equation φ hφ s T hs P₀ P ρ hcρ hρ χ hχ p s₀ x t ht)


end KS.Stability
