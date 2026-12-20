import KS.Stability.PhysicalSpace.TubeCutMaterial
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Derivatives in the true reference chart use d(t)/w once per spatial
derivative. The same profile qualifications also apply to frozen time. -/
theorem physical_tube_cut_spatial_jet (ψ ψ₁ ψ₂ : ℝ → ℝ)
    (h₁ : ∀ z,HasDerivAt ψ (ψ₁ z) z) (h₂ : ∀ z,HasDerivAt ψ₁ (ψ₂ z) z)
    (l d v e o u w t : ℝ) (hd : 0<d+e*t) :
    let a := (d+e*t)/w
    let q := physicalTubeCut ψ l d v e o u w t
    let q₁ := fun y => a*physicalTubeCut ψ₁ l d v e o u w t y
    let q₂ := fun y => a^2*physicalTubeCut ψ₂ l d v e o u w t y
    (∀ y,HasDerivAt q (q₁ y) y) ∧ (∀ y,HasDerivAt q₁ (q₂ y) y) := by
  intro a q q₁ q₂
  constructor
  · intro y
    have H := (physical_tube_cut_material ψ ψ₁ h₁ l d v e o u w t y 0 hd).1
    convert H using 1; dsimp [q₁,a,physicalTubeCut]; ring
  · intro y
    have H := (physical_tube_cut_material ψ₁ ψ₂ h₂ l d v e o u w t y 0 hd).1.const_mul a
    convert H using 1; dsimp [q₁,q₂,a,physicalTubeCut]; ring
end KS.Stability
