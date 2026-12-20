import KS.Stability.Clamped.ReverseFiniteAncestorMaterial
import KS.Stability.PhysicalSpace.ActualPhysicalFiniteObservedMaterial
import KS.Stability.PhysicalSpace.HeightWeightAllLineBounds

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability

/-- No extra PDE regularity premise is needed to construct a protection
certificate. The only remaining conditions are positive physical time,
the actual layer cap, and its finite two-foot spatial buffer. -/
theorem actual_ancestor_protection {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (c d : ℝ)
    (ha : 0<j.a) (hL : 0<j.L)
    (hInner : Ioo c d ⊆ Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (hBuf : ∀ x∈Ioo c d,∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))) :
    ∃ P : ObservedAncestorProtection j,P.c=c ∧ P.d=d := by
  obtain ⟨K,hK⟩ := physicalKSHeightSlope_uniform_lipschitz φ hφ ha j.hab
  have hSlope : ∀ t∈Ioo j.a j.b,∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤(K:ℝ)*|y-z| := by
    intro t ht y _ z _
    have H := (hK t ⟨ht.1.le,ht.2.le⟩).dist_le_mul
      (y+j.speed*(t-j.epoch)) (z+j.speed*(t-j.epoch))
    rw [Real.dist_eq,Real.dist_eq,show
      (y+j.speed*(t-j.epoch))-(z+j.speed*(t-j.epoch))=y-z by ring] at H
    change |(physicalKSHeightSlope φ hφ t (y+j.speed*(t-j.epoch))-j.speed)-
      (physicalKSHeightSlope φ hφ t (z+j.speed*(t-j.epoch))-j.speed)|≤_
    convert H using 1
    congr 1
    ring
  exact ⟨⟨c,d,K,ha,hL,K.coe_nonneg,hInner,hBuf,hSlope,
    physicalKSGalileanVelocity_measurable φ hφ j.speed j.epoch,
    physicalKSGalileanLinearError_measurable φ hφ j.speed j.epoch⟩,rfl,rfl⟩

end KS.Stability
