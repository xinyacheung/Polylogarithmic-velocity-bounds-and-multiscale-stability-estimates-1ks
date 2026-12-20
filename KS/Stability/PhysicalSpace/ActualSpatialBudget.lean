import KS.Stability.Estimates.ConjugatedActualRegularity
import KS.Stability.PhysicalSpace.ActualPressure

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace KS.Stability

/-- On one true height tangent, combine the joint spatial form with the
common linear forcing before charging quartic slope and curvature. -/
theorem actual_spatial_budget {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {t : ℝ} (ht : 0 < t)
    (P : H1) (Z : H2) (hZ : h2ToL2 Z = h1D1 P) (z : ℝ)
    (hz : ∀ᵐ x ∂volume, |(∑ j, θ j)*deriv (physicalKSHeightSlope φ hφ t) x| ≤ z) :
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let A := deriv B
    let W := fun x => (h1Representative P x).re
    let Y := fun x => Real.exp (-B x)*W x
    (∫ x, linearizedHeightWeakJetDensity (B x) (A x) (deriv A x) 0 (W x)
      (h2Representative0 Z x).re (h2Representative1 Z x).re) -
      ((∑ j, θ j)/2)*(∫ x, physicalKSHeightLinearTerm φ hφ t x*(Y x)^2) ≤
      -(1/4 : ℝ)*(∫ x, (deriv (deriv Y) x)^2) + 513*(∫ x, (A x^2*Y x)^2) +
      34*(∫ x, (deriv A x*Y x)^2) + (4+(1+65*z^2)/4)*(∫ x, (Y x)^2) := by
  let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
  let A := deriv B
  let W := fun x => (h1Representative P x).re
  let Y := fun x => Real.exp (-B x)*W x
  obtain ⟨hb,_,K,hK⟩ := physicalKSLayerWeight_spatial φ hφ h θ hh ht
  obtain ⟨hW,h1,h2,_,_,_⟩ := actual_slice P Z hZ
  obtain ⟨hY,hd,ha,ha₁,hy₀,hy₁,hy₂,hA₂,hDA,hAY₁,hAY⟩ :=
    conjugated_actual_regularity φ hφ h θ hh ht P Z hZ
  have H := spatial_coercivity A Y hK hY hd ha ha₁ hy₀ hy₁ hy₂ hA₂ hDA hAY₁ hAY
  have L := actual_pressure φ hφ ht (∑ j, θ j) z hz Y hY hd ha ha₁ hy₀ hy₁ hy₂
  let J := fun x => linearizedHeightWeakJetDensity (B x) (A x) (deriv A x) 0 (W x)
      (h2Representative0 Z x).re (h2Representative1 Z x).re
  have he : (∫ x, J x) = ∫ x, -(deriv (deriv Y) x+A x^2*Y x)^2 +
      (2*(A x*deriv Y x)+deriv A x*Y x)^2+(deriv Y x)^2-(A x*Y x)^2 := by
    apply integral_congr_ae
    filter_upwards [linearizedHeight_conjugation_to_jet_ae B W (fun _ => 0) hb hK hW] with x hx
    change deriv W = _ at h1
    change deriv (deriv W) = _ at h2
    rw [h2,h1] at hx
    simpa only [J,Y,A,zero_mul,add_zero,mul_assoc] using hx.symm
  dsimp only at H ⊢
  change (∫ x, J x) - _ ≤ _
  rw [he]
  linarith only [H,L]

end KS.Stability
