import KS.Stability.PhysicalSpace.LinearizedHeightFiniteUnique
import KS.Stability.PhysicalSpace.LinearizedHeightInverse
import KS.Stability.PhysicalSpace.LinearizedHeightRegularity

open scoped NNReal

namespace KS.Stability

/-- On each closed positive tail of the assembled weak solution, the same
conservative slope has a continuous H² lift. -/
theorem IsPhysicalLinearizedHeight.exists_H2_tail (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0) (hδ : 0 < δ)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    ∃ Z : C(Set.Icc (δ : ℝ) (T : ℝ), H2), ∀ t,
      h2ToL2 (Z t) = h1D1 (P (includeTimeIntervalFrom δ T t)) :=
  linearizedSlope_mild_exists_H2_tail T δ hδ _ _ _
    (hP.mild φ₀ hφ s T P₀ P).2

/-- The conservative tangent on the entire finite window is the derivative
of the very same primitive that satisfies the weak height equation. -/
theorem exists_physical_linearizedHeight_finite_with_conservative_slope (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (hP₀ : star (h1ToL2 P₀) = h1ToL2 P₀) :
    ∃ P : C(TimeInterval T, H1), IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P ∧
      (heightSlopeTrajectory T P = linearTrajectory 0 T (h1D1 P₀) -
        linearizedSlopeDuhamel T (shiftedKSHeightSlope φ₀ hφ s T) (heightSlopeTrajectory T P)) ∧
      ∀ δ : ℝ≥0, 0 < δ → ∃ Z : C(Set.Icc (δ : ℝ) (T : ℝ), H2),
        ∀ t, h2ToL2 (Z t) = h1D1 (P (includeTimeIntervalFrom δ T t)) := by
  obtain ⟨P, hP⟩ := exists_physical_linearizedHeight_finite φ₀ hφ s T P₀ hP₀
  exact ⟨P, hP, (hP.mild φ₀ hφ s T P₀ P).2, fun δ hδ => hP.exists_H2_tail φ₀ hφ s T δ hδ P₀ P⟩

/-- Existence and uniqueness in the actual finite-window integrated weak class. -/
theorem existsUnique_physical_linearizedHeight_finite (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (hP₀ : star (h1ToL2 P₀) = h1ToL2 P₀) :
    ∃! P : C(TimeInterval T, H1), IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P := by
  obtain ⟨P, hP⟩ := exists_physical_linearizedHeight_finite φ₀ hφ s T P₀ hP₀
  exact ⟨P, hP, fun Q hQ => physicalLinearizedHeight_unique_finite φ₀ hφ s T P₀ Q P hQ hP⟩


end KS.Stability
