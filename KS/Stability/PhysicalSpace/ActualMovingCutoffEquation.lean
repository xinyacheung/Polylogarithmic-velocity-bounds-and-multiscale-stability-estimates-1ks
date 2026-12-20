import KS.Stability.PhysicalSpace.ActualMovingDrift

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- A fixed cutoff in the Galilean frame keeps both the actual drift
commutator and all spatial cutoff errors, with moving drift U-p. -/
theorem IsPhysicalLinearizedHeight.hasDerivAt_moving_cutoff_equation
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (p s₀ x t : ℝ) (ht : t ∈ Ioo (s : ℝ) ((s : ℝ)+(T : ℝ))) :
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let Vₚ := fun τ y => V τ (y+p*(τ-s₀))
    let W := fun τ y => χ y*Vₚ τ y
    let U := physicalKSHeightSlope φ hφ t
    let Uₚ := fun y => U (y+p*(t-s₀))-p
    let τ : TimeInterval T := ⟨t-(s : ℝ),by linarith only [ht.1],by linarith only [ht.2]⟩
    let z := fun w => ((h1D1 (P τ)) w).re
    HasDerivAt (fun σ => W σ x)
      (-iteratedDeriv 4 (W t) x-iteratedDeriv 2 (W t) x-Uₚ x*deriv (W t) x+
        (χ x*centeredLinearizedHeightDriftError ρ U z (x+p*(t-s₀))+
        linearizedHeightCutoffSource χ (Vₚ t) Uₚ x)) t := by
  dsimp only
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let Vₚ := fun τ y => V τ (y+p*(τ-s₀))
  let W := fun τ y => χ y*Vₚ τ y
  let U := physicalKSHeightSlope φ hφ t
  let Uₚ := fun y => U (y+p*(t-s₀))-p
  let τ : TimeInterval T := ⟨t-(s : ℝ),by linarith only [ht.1],by linarith only [ht.2]⟩
  let z := fun w => ((h1D1 (P τ)) w).re
  let g := p*(t-s₀)
  let E := centeredLinearizedHeightDriftError ρ U z (x+g)
  have hτ : (s : ℝ)+(τ : ℝ) = t := by dsimp [τ]; ring
  have hV₄ := hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hcρ τ
  change ContDiff ℝ 4 (V ((s : ℝ)+(τ : ℝ))) at hV₄
  rw [hτ] at hV₄
  have hVP₄ : ContDiff ℝ 4 (Vₚ t) := hV₄.comp (contDiff_id.add contDiff_const)
  have hShift (n : ℕ) : iteratedDeriv n (Vₚ t) x = iteratedDeriv n (V t) (x+g) := by
    change iteratedDeriv n (fun y : ℝ => V t (y+g)) x = _
    rw [iteratedDeriv_comp_add_const]
  have hShift₁ : deriv (Vₚ t) x = deriv (V t) (x+g) := by simpa only [iteratedDeriv_one] using hShift 1
  have hD := (hP.hasDerivAt_moving_regularized_drift φ hφ s T hs P₀ P ρ hcρ hρ p s₀ x t ht).const_mul (χ x)
  change HasDerivAt (fun σ => W σ x)
    (χ x*(-iteratedDeriv 4 (V t) (x+g)-iteratedDeriv 2 (V t) (x+g)-
      Uₚ x*deriv (V t) (x+g)+E)) t at hD
  rw [← hShift 4,← hShift 2,←hShift₁] at hD
  have hcut := linearizedHeightCutoffSource_eq χ (Vₚ t) Uₚ hχ hVP₄ x
  dsimp only at hcut
  change HasDerivAt (fun σ => W σ x)
    (-iteratedDeriv 4 (W t) x-iteratedDeriv 2 (W t) x-Uₚ x*deriv (W t) x+
      (χ x*E+linearizedHeightCutoffSource χ (Vₚ t) Uₚ x)) t
  rw [mul_add,hcut] at hD
  convert hD using 1
  ring


end KS.Stability
