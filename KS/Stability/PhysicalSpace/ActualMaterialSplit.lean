import KS.Stability.PhysicalSpace.LayerWeakJetCoefficients
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJet

open Set Filter MeasureTheory
open scoped BigOperators

namespace KS.Stability

/-- Separate the signed physical terms in the actual finite-layer density
without dropping geometry, the background compression, or any gap slopes. -/
theorem actual_material_split {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {a c t : ℝ} (ha : 0 < a) (hac : a ≤ c) (ht : t ∈ Icc a c)
    (P : H1) (Z : H2) :
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hac
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let A := deriv B
    let W := fun x => (h1Representative P x).re
    let W₁ := fun x => (h2Representative0 Z x).re
    let W₂ := fun x => (h2Representative1 Z x).re
    let Y := fun x => Real.exp (-B x)*W x
    let q := deriv (physicalKSHeightSlope φ hφ t)
    let e := physicalKSHeightLinearTerm φ hφ t
    let err := fun x => ∑ j, θ j*physicalKSFootError φ hφ (h j) hac (t,x)
    let geom := fun x => ∑ j, θ j*physicalKSFootGeometry φ hφ (h j) hac (t,x)
    let S := fun x => ∑ j, θ j*(deriv (physicalKSHeightGap φ hφ (h j) t) x)^2
    ∀ᵐ x ∂volume,
      linearizedHeightWeakJetDensity (F.1 (t,x)) (F.2.1 (t,x)) (F.2.2.1 (t,x)) (F.2.2.2 (t,x))
        (W x) (W₁ x) (W₂ x) =
      linearizedHeightWeakJetDensity (B x) (A x) (deriv A x) 0 (W x) (W₁ x) (W₂ x) +
        (q x/2 - ((∑ j, θ j)/2)*e x + err x/2 - geom x/2 - S x/4)*(Y x)^2 := by
  dsimp only
  obtain ⟨hp,hA⟩ := physicalLayerWeakJetCoefficients_on_window φ hφ h θ hh ha hac ht
  filter_upwards [hA] with x hx
  obtain ⟨h0,h1,hm⟩ := hp x
  rw [h0,h1,← hx,hm]
  let b := ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
  let e := physicalKSHeightLinearTerm φ hφ t x
  let f := fun j => physicalKSFootError φ hφ (h j) hac (t,x)
  let g := fun j => physicalKSFootGeometry φ hφ (h j) hac (t,x)
  let d := fun j => deriv (physicalKSHeightGap φ hφ (h j) t) x
  have he : (∑ j, (θ j/2)*(e-f j+g j+(d j)^2/2)) =
      ((∑ j, θ j)/2)*e - (∑ j, θ j*f j)/2 + (∑ j, θ j*g j)/2 + (∑ j, θ j*(d j)^2)/4 := by
    rw [div_mul_eq_mul_div,Finset.sum_mul]
    simp only [Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hExp : Real.exp (-2*b) = (Real.exp (-b))^2 := by
    rw [sq,← Real.exp_add]; congr 1; ring
  unfold linearizedHeightWeakJetDensity
  rw [he,hExp]
  ring

end KS.Stability
