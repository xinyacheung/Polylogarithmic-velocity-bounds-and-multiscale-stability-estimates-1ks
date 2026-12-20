import KS.Stability.PhysicalSpace.ActualMovingSourceIdentification

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Identify the same real source at a fixed positive elapsed time.
Subtype proof irrelevance only matches the elapsed-time witness, and
the real physical shift is unchanged. -/
theorem IsPhysicalLinearizedHeight.actual_moving_regularized_source_slice
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (t₀ : TimeInterval T)
    (ht₀ : 0 < (t₀ : ℝ)) (htT : (t₀ : ℝ) < T)
    (ρ : Schwartz) (hρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρR : ∀ y, (ρ y).im = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) (p s₀ x : ℝ) :
    let t := (s : ℝ)+(t₀ : ℝ)
    let g := p*(t-s₀)
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
    let Vₚ := fun x => V (x+g)
    let W := fun x => χ x*Vₚ x
    let U := physicalKSHeightSlope φ hφ t
    let Uₚ := physicalKSGalileanVelocity φ hφ p s₀ t
    let J := χ x*((linearizedHeightWeakRHS φ hφ s T P
      (centeredLinearizedHeightKernel ρ (x+g)) (t-s)).re+p*deriv V (x+g))
    let R := χ x*centeredLinearizedHeightDriftError ρ U
        (fun y => ((h1D1 (P t₀)) y).re) (x+g)+linearizedHeightCutoffSource χ Vₚ Uₚ x
    J = -iteratedDeriv 4 W x-iteratedDeriv 2 W x-Uₚ x*deriv W x+R := by
  let t := (s : ℝ)+(t₀ : ℝ)
  have ht' : t ∈ Ioo (s : ℝ) ((s : ℝ)+(T : ℝ)) :=
    ⟨by linarith only [ht₀],by linarith only [htT]⟩
  let τ : TimeInterval T := ⟨t-(s : ℝ),by linarith only [ht'.1],by linarith only [ht'.2]⟩
  have hτ : τ=t₀ := by apply Subtype.ext; dsimp [τ,t]; ring
  have H := hP.moving_signed_trace_source φ hφ s T hs P₀ P ρ hρ hρR χ hχ p s₀ x t ht'
  have ee : ∀ (f : H1 → Prop), f (P τ) → f (P t₀) := by
    intro f h
    simpa only [hτ] using h
  apply ee (fun P' =>
    let g := p*(t-s₀)
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
    let Vₚ := fun x => V (x+g)
    let W := fun x => χ x*Vₚ x
    let U := physicalKSHeightSlope φ hφ t
    let Uₚ := physicalKSGalileanVelocity φ hφ p s₀ t
    (χ x*((linearizedHeightWeakRHS φ hφ s T P
      (centeredLinearizedHeightKernel ρ (x+g)) (t-s)).re+p*deriv V (x+g))) =
      -iteratedDeriv 4 W x-iteratedDeriv 2 W x-Uₚ x*deriv W x+
        (χ x*centeredLinearizedHeightDriftError ρ U
          (fun y => ((h1D1 P') y).re) (x+g)+linearizedHeightCutoffSource χ Vₚ Uₚ x))
  exact H


end KS.Stability
