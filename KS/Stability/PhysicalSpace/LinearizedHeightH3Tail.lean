import KS.Stability.PhysicalSpace.LinearizedHeightFiniteSlope
import KS.Foundations.H3Characterization

open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS.Stability

/-- The actual finite-window primitive itself is continuous in H³ on each
closed positive tail. Both it and its H² derivative are the same objects as
in the finite-window weak law. -/
theorem IsPhysicalLinearizedHeight.exists_H3_primitive_tail (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0) (hδ : 0 < δ)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    ∃ (V : C(Set.Icc (δ : ℝ) (T : ℝ), H3)) (Z : C(Set.Icc (δ : ℝ) (T : ℝ), H2)),
      (∀ t, h3ToH1 (V t) = P (includeTimeIntervalFrom δ T t)) ∧
      (∀ t, h3D1ToH2 (V t) = Z t) ∧
      ∀ t, h2ToL2 (Z t) = h1D1 (P (includeTimeIntervalFrom δ T t)) := by
  obtain ⟨Z, hZ⟩ := hP.exists_H2_tail φ₀ hφ s T δ hδ P₀ P
  let a := (heightValueTrajectory T P).comp (includeTimeIntervalFrom δ T)
  have hgraph (t : Set.Icc (δ : ℝ) (T : ℝ)) :
      ∂_{(1 : ℝ)} (a t : 𝓢'(ℝ, ℂ)) = (h2ToL2 (Z t) : 𝓢'(ℝ, ℂ)) := by
    rw [hZ t]
    exact (h1D1_toDistribution (P (includeTimeIntervalFrom δ T t))).symm
  refine ⟨h3LiftContinuousMap a Z, Z, ?_, h3D1ToH2_h3LiftContinuousMap a Z hgraph, hZ⟩
  intro t
  apply h1ToL2_injective
  exact h3ToL2_h3LiftContinuousMap a Z hgraph t


end KS.Stability
