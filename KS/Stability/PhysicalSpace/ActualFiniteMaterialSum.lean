import KS.Stability.PhysicalSpace.ActualPhysicalFiniteObservedMaterial
import KS.Stability.PhysicalSpace.ActualFiniteTimeDerivativeSum
import KS.Stability.PhysicalSpace.ActualFiniteFootError

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The measured foot interpolant of an actual ancestor, at the same
true receiving point expressed in that ancestor's frame. -/
noncomputable def PhysicalFiniteHeightLayer.observedFootError {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  j.ownFootError (z.1,z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch))

/-- The signed material rate of the one finite ancestor sum. The
ambient physical term is evaluated at one and the same point in
every layer. -/
theorem physicalFiniteObservedLayers_material_sum_ae
    {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ l r : ℝ)
    (c d K : Fin n → ℝ)
    (hPos : ∀ i, 0 < (j i).a) (hL : ∀ i, 0 < (j i).L) (hK : ∀ i, 0 ≤ K i)
    (hInner : ∀ i, Ioo (c i) (d i) ⊆
      Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (hBuf : ∀ i x, x ∈ Ioo (c i) (d i) → ∀ y, |y-x| ≤ 4*(j i).age*((j i).L : ℝ) →
      y ∈ Icc ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (hSlope : ∀ i t, t ∈ Ioo (j i).a (j i).b → ∀ y ∈ Ioo (j i).u (j i).v, ∀ z ∈ Ioo (j i).u (j i).v,
      |physicalKSGalileanVelocity φ hφ (j i).speed (j i).epoch t y-
        physicalKSGalileanVelocity φ hφ (j i).speed (j i).epoch t z| ≤ (K i)*|y-z|) :
    let B := fun t x => ∑ i,(j i).observe p s₀ x t
    let xPhysical := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
    let e := fun z : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ z.1 (xPhysical z)
    let U := physicalKSGalileanVelocity φ hφ p s₀
    ∀ᵐ z ∂((volume : Measure ℝ).prod volume), 0 < z.1 → z.2 ∈ Icc l r →
      (∀ i, z.1 ∈ Ioo (j i).a (j i).b) →
      (∀ i x, x ∈ Icc l r →
        x+p*(z.1-s₀)-(j i).speed*(z.1-(j i).epoch) ∈ Ioo (c i) (d i)) →
      deriv (fun t => B t z.2) z.1+U z.1 z.2*deriv (B z.1) z.2 =
        ∑ i,(j i).θ/2*(e z-(j i).observedFootError p s₀ z+(j i).observedGeometry p s₀ z.1 z.2+
          (deriv ((j i).bareObservation p s₀ z.1) z.2)^2/2) := by
  dsimp only
  have H := ae_all_iff.mpr (fun i : Fin n => (j i).observe_actual_material_ae p s₀
    (c i) (d i) (K i) (hPos i) (hL i) (hK i) (hInner i) (hBuf i) (hSlope i))
  filter_upwards [H,physicalFiniteObservedLayers_total_time_deriv_ae j p s₀]
    with z hLaws hTime ht hx hTimes hBoxes
  have hClosed (i : Fin n) : z.1 ∈ Icc (j i).a (j i).b := ⟨(hTimes i).1.le,(hTimes i).2.le⟩
  have hSpatialBuf i x hx := hInner i (hBoxes i x hx)
  obtain ⟨_,hB,_,_⟩ := physicalFiniteObservedLayers_local_weight j p s₀ z.1 l r ht hClosed hSpatialBuf
  rw [hTime.deriv,hB z.2 hx,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have P := hLaws i ⟨hTimes i,hBoxes i z.2 hx⟩
  have hE : z.2+p*(z.1-s₀)-(j i).speed*(z.1-(j i).epoch)+
      (j i).speed*(z.1-(j i).epoch) = z.2+p*(z.1-s₀) := by ring
  simpa only [PhysicalFiniteHeightLayer.observedFootError,PhysicalFiniteHeightLayer.ownFootError,
    PhysicalFiniteHeightLayer.ownLinearError,hE] using P


end KS.Stability
