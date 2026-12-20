import KS.Stability.PhysicalSpace.ActualMovingRegularizedPrimitive

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- At the same physical time and shifted position, the genuine moving
convolution retains its original commutator. Only the transport
coefficient is shifted by the frame speed. -/
theorem IsPhysicalLinearizedHeight.hasDerivAt_moving_regularized_drift
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (p s₀ x t : ℝ) (ht : t ∈ Ioo (s : ℝ) ((s : ℝ)+(T : ℝ))) :
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let y := x+p*(t-s₀)
    let τ : TimeInterval T := ⟨t-(s : ℝ),by linarith only [ht.1],by linarith only [ht.2]⟩
    let U := physicalKSHeightSlope φ hφ t
    let z := fun w => ((h1D1 (P τ)) w).re
    HasDerivAt (fun σ => V σ (x+p*(σ-s₀)))
      (-iteratedDeriv 4 (V t) y-iteratedDeriv 2 (V t) y-
        (U y-p)*deriv (V t) y+centeredLinearizedHeightDriftError ρ U z y) t := by
  dsimp only
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let y := x+p*(t-s₀)
  let τ : TimeInterval T := ⟨t-(s : ℝ),by linarith only [ht.1],by linarith only [ht.2]⟩
  let U := physicalKSHeightSlope φ hφ t
  let z := fun w => ((h1D1 (P τ)) w).re
  have E : (s : ℝ)+(τ : ℝ)=t := by dsimp [τ]; ring
  have hR := hP.regularized_RHS_with_drift_error φ hφ s T hs P₀ P ρ hcρ hρ τ y
  dsimp only at hR
  change (linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ y) (t-s)).re =
    -iteratedDeriv 4 (V ((s : ℝ)+(τ : ℝ))) y-iteratedDeriv 2 (V ((s : ℝ)+(τ : ℝ))) y-
    physicalKSHeightSlope φ hφ ((s : ℝ)+(τ : ℝ)) y*
      deriv (V ((s : ℝ)+(τ : ℝ))) y+
    centeredLinearizedHeightDriftError ρ (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ : ℝ))) z y at hR
  rw [E] at hR
  have H := hP.hasDerivAt_moving_regularized_value φ hφ s T P₀ P ρ hcρ p s₀ x t ht
  change HasDerivAt (fun σ => V σ (x+p*(σ-s₀)))
    ((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ y) (t-s)).re+
      p*deriv (V t) y) t at H
  rw [hR] at H
  convert H using 1
  ring


end KS.Stability
