import KS.Stability.PhysicalSpace.ActualPhysicalSpatialJetsMeasurable

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- The measured material law for a genuine finite ancestor, with
the underlying slopes and fluxes measured by the actual W34 orbit. -/
theorem PhysicalFiniteHeightLayer.observe_actual_material_ae
    {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
    (p s₀ c d K : ℝ) (ha : 0 < j.a) (hL : 0 < j.L) (hK : 0 ≤ K)
    (hInner : Ioo c d ⊆ Ioo (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ)))
    (hBuf : ∀ x ∈ Ioo c d, ∀ y, |y-x| ≤ 4*j.age*(j.L : ℝ) →
      y ∈ Icc (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ)))
    (hSlope : ∀ t ∈ Ioo j.a j.b, ∀ y ∈ Ioo j.u j.v, ∀ z ∈ Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z| ≤ K*|y-z|)
    :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let e := fun t y => physicalKSHeightLinearTerm φ hφ t (y+j.speed*(t-j.epoch))
    let S := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch))
    let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
    let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
    let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
    let e_c := fun z : ℝ × ℝ => (1-w z)*e z.1 (l z)+w z*e z.1 (r z)
    ∀ᵐ z ∂((volume : Measure ℝ).prod volume), S z ∈ Ioo j.a j.b ×ˢ Ioo c d →
      deriv (j.observe p s₀ z.2) z.1+
        physicalKSGalileanVelocity φ hφ p s₀ z.1 z.2*
          deriv (fun x => j.observe p s₀ x z.1) z.2 =
        j.θ/2*(e z.1 (S z).2-e_c (S z)+j.observedGeometry p s₀ z.1 z.2+
          (deriv (j.bareObservation p s₀ z.1) z.2)^2/2) := by
  exact j.observe_material_ae p s₀ c d K ha hL hK hInner hBuf hSlope
    (physicalKSGalileanVelocity_measurable φ hφ j.speed j.epoch)
    (physicalKSGalileanLinearError_measurable φ hφ j.speed j.epoch)


end KS.Stability
