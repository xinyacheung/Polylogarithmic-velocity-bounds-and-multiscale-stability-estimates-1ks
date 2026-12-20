import KS.Stability.PhysicalSpace.LinearizedHeightSpatialSmoothing

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- Apply the exact H1 spatial form to a compactly cut, actually mollified
solution, with all side traces supplied by the cutoff. The snapshot time
runs over the same physical interval as the tested weak evolution. -/
theorem IsPhysicalLinearizedHeight.regularized_cutoff_H1_form (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hρ : HasCompactSupport (ρ : ℝ → ℂ)) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    {h θ : ℝ} (hh : 0 < h) :
    let a := (s : ℝ)
    let c := (s : ℝ) + (T : ℝ)
    let hac : a ≤ c := le_add_of_nonneg_right T.property
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let Δ := physicalKSHeightGap φ₀ hφ h
    let U := physicalKSHeightSlope φ₀ hφ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    ∀ᵐ t : ℝ, t ∈ Ioo a c →
      ∀ l r : ℝ, χ l = 0 → χ r = 0 → deriv χ l = 0 → deriv χ r = 0 →
      let W := fun x => χ x * V t x
      let Y := fun x => Real.exp (-b t x) * W x
      let Q := fun x => Real.exp (-b t x) * Y x
      let A := deriv (b t)
      let W₂ := deriv (deriv W)
      let W₄ := deriv (deriv W₂)
      (∫ x in l..r, (-(W₄ x) - W₂ x) * Q x) +
        (∫ x in l..r, (deriv (U t) x / 2 -
           (deriv (fun v => b v x) t + U t x * A x)) * Y x ^ 2) =
      (∫ x in l..r, -((deriv (deriv Y) x + A x ^ 2 * Y x) ^ 2) +
        (2 * A x * deriv Y x + deriv A x * Y x) ^ 2 + deriv Y x ^ 2 - (A x * Y x) ^ 2) +
        (∫ x in l..r, (deriv (U t) x / 2 - (θ / 2) *
          (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t, x) +
            physicalKSFootGeometry φ₀ hφ h hac (t, x) + (deriv (Δ t) x) ^ 2 / 2)) * Y x ^ 2) := by
  dsimp only
  have ha : 0 < (s : ℝ) := hs
  have hac : (s : ℝ) ≤ (s : ℝ) + (T : ℝ) := le_add_of_nonneg_right T.property
  filter_upwards [physicalKSHeightWeight_ae_H1_form φ₀ hφ (θ := θ) hh ha hac] with t ht
  intro htm l r hl hr hdl hdr
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let W := fun x => χ x * V t x
  let q : TimeInterval T := ⟨t - s, sub_nonneg.mpr htm.1.le, by linarith only [htm.2]⟩
  have hq : (s : ℝ) + (q : ℝ) = t := add_sub_cancel (s : ℝ) t
  have hV : ContDiff ℝ 4 (V t) :=
    hq ▸ hP.regularizedValue_contDiff_four φ₀ hφ s T P₀ P ρ hρ q
  have hW : ContDiff ℝ 4 W := hχ.mul hV
  have hW₀ (x : ℝ) (hx : χ x = 0) : W x = 0 := by simp only [W, hx, zero_mul]
  have hW₁ (x : ℝ) (hx : χ x = 0) (hdx : deriv χ x = 0) : deriv W x = 0 := by
    have hc := (hχ.differentiable (by norm_num) x).hasDerivAt
    have hv := (hV.differentiable (by norm_num) x).hasDerivAt
    have he := (hc.fun_mul hv).deriv
    simpa only [W, hx, hdx, zero_mul, zero_add] using he
  exact ht htm W hW l r (hW₀ l hl) (hW₀ r hr) (hW₁ l hl hdl) (hW₁ r hr hdr)


end KS.Stability
