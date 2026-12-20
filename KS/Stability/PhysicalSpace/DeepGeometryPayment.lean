import KS.Stability.PhysicalSpace.DeepPastPDE
import KS.Stability.PhysicalSpace.LayerSignedFields

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace KS.Stability

/-- On a true deep past the current layer yields a signed geometric
payment on the very same co-moving test density as the ancestor energy.
The other layers retain their nonnegative geometric terms. -/
theorem physicalKS_deep_geometry_integrated {n : ℕ} (j₀ : Fin n) (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (h θ : Fin n → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j)
    {a t₀ x₀ L X R : ℝ} (ha : 0 < a) (hat : a ≤ t₀) (hL : 0 < L)
    (hLip : ∀ t ∈ Icc a t₀, ∀ x y, |physicalKSHeight φ hφ t x-physicalKSHeight φ hφ t y| ≤ L*|x-y|)
    (hDeep : ∀ t ∈ Icc a t₀, ∀ x, |x-x₀| ≤ R →
      0 < X ∧ X ≤ physicalKSHeightGap φ hφ (h j₀) t x)
    (μ : Measure (ℝ × ℝ)) (Y : ℝ × ℝ → ℝ)
    (hOn : ∀ᵐ p ∂μ, p.1 ∈ Icc a t₀ ∧ (Y p = 0 ∨ |p.2-x₀| ≤ R))
    (hMass : MemLp Y 2 μ)
    (hInt : Integrable (fun p => (physicalLayerSignedFields φ hφ h θ hat).2.1 p*(Y p)^2) μ) :
    (θ j₀* (X^2/(8*(h j₀)^2*L^2)))*(∫ p, (Y p)^2 ∂μ) ≤
      ∫ p, (physicalLayerSignedFields φ hφ h θ hat).2.1 p*(Y p)^2 ∂μ := by
  let c := θ j₀*(X^2/(8*(h j₀)^2*L^2))
  change c*(∫ p, (Y p)^2 ∂μ) ≤ _
  rw [←integral_const_mul]
  apply integral_mono_ae (hMass.integrable_sq.const_mul c) hInt
  filter_upwards [hOn] with p hp
  rcases p with ⟨t,x⟩
  rcases hp.2 with hy|hx
  · rw [hy,sq,zero_mul,mul_zero,mul_zero]
  · have H := hDeep t hp.1 x hx
    have hg := physicalKS_deep_gap_foot_geometry φ hφ (hh j₀) hat hp.1
      (ha.trans_le hp.1.1) hL H.1 (hLip t hp.1) H.2
    have hG (j : Fin n) : 0 ≤ physicalKSFootGeometry φ hφ (h j) hat (t,x) := by
      obtain ⟨hl,hr⟩ := physicalKSFeet_in_common_box φ hφ (hh j) hat hp.1
        (ha.trans_le hp.1.1) hL.le (hLip t hp.1) (x := x)
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hr.1)) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change c ≤ ∑ j : Fin n, θ j*physicalKSFootGeometry φ hφ (h j) hat (t,x)
    exact (mul_le_mul_of_nonneg_left hg (hθ j₀)).trans
      (Finset.single_le_sum (fun j _ => mul_nonneg (hθ j) (hG j)) (Finset.mem_univ _))


end KS.Stability
