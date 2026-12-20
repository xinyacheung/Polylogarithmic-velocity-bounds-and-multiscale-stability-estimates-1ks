import KS.Stability.PhysicalSpace.ActualFiniteLayersClampedWeakForm
import KS.Stability.PhysicalSpace.ActualMovingRegularizedPrimitive

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The clamped local spatial pairing is used on the actual moving
mollified primitive, with the same finite physical ancestor observations.
The physical cutoff's two endpoint data give the required clamped traces. -/
theorem IsPhysicalLinearizedHeight.actual_moving_layered_spatial_form
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (t₀ : TimeInterval T)
    (ht : 0 < (s : ℝ)+(t₀ : ℝ)) (ρ : Schwartz) (hρ : HasCompactSupport (ρ : ℝ → ℂ))
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ c d : ℝ)
    (hcd : c < d) (htI : ∀ i, (s : ℝ)+(t₀ : ℝ) ∈ Icc (j i).a (j i).b)
    (hBuf : ∀ i x, x ∈ Icc c d →
      x+p*((s : ℝ)+(t₀ : ℝ)-s₀)-(j i).speed*((s : ℝ)+(t₀ : ℝ)-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hc : χ c = 0) (hd : χ d = 0) (hc₁ : deriv χ c = 0) (hd₁ : deriv χ d = 0) :
    let t := (s : ℝ)+(t₀ : ℝ)
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
    let W := fun x => χ x*V (x+p*(t-s₀))
    let B := fun x => ∑ i, (j i).observe p s₀ x t
    let Y := fun x => Real.exp (-B x)*W x
    let A := deriv B
    let Q := fun x => Real.exp (-B x)*Y x
    let U := physicalKSGalileanVelocity φ hφ p s₀ t
    let W₂ := deriv (deriv W)
    let W₄ := deriv (deriv W₂)
    ((∫ x in c..d,(-W₄ x-W₂ x)*Q x) =
      ∫ x in c..d,-((deriv (deriv Y) x+A x^2*Y x)^2)+
        (2*A x*deriv Y x+deriv A x*Y x)^2+deriv Y x^2-(A x*Y x)^2) ∧
    ((∫ x in c..d,(-U x*deriv W x)*Q x) =
      ∫ x in c..d,(deriv U x/2-U x*A x)*(Y x)^2) := by
  dsimp only
  let t := (s : ℝ)+(t₀ : ℝ)
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
  let Vₚ := fun x => V (x+p*(t-s₀))
  let W := fun x => χ x*Vₚ x
  have hV : ContDiff ℝ 4 V := hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hρ t₀
  have hVₚ : ContDiff ℝ 4 Vₚ := hV.comp (contDiff_id.add contDiff_const)
  have hW : ContDiff ℝ 4 W := hχ.mul hVₚ
  have hEnd (x : ℝ) (hx : χ x=0) (hx₁ : deriv χ x=0) : W x=0 ∧ deriv W x=0 := by
    refine ⟨by simp [W,hx],?_⟩
    have H := ((hχ.differentiable (by norm_num) x).hasDerivAt.fun_mul
      (hVₚ.differentiable (by norm_num) x).hasDerivAt).deriv
    change deriv W x = _ at H
    simpa only [hx,hx₁,zero_mul,mul_zero,add_zero] using H
  exact physicalFiniteObservedLayers_clamped_weak_form j p s₀ t c d ht hcd htI hBuf W hW
    (hEnd c hc hc₁).1 (hEnd d hd hd₁).1 (hEnd c hc hc₁).2 (hEnd d hd hd₁).2


end KS.Stability
