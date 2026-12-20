import KS.Stability.PhysicalSpace.LinearizedHeight

open scoped NNReal

namespace KS.Stability

/-- Slope uniqueness on an admissible step. No reality assumption is needed. -/
theorem linearizedSlope_mild_unique (T : ℝ≥0) (u z₁ z₂ : Trajectory T) (f : L2)
    (hsmall : 2 * duhamelBound 0 T * ‖u‖ ≤ 1 / 2)
    (h₁ : z₁ = linearTrajectory 0 T f - linearizedSlopeDuhamel T u z₁)
    (h₂ : z₂ = linearTrajectory 0 T f - linearizedSlopeDuhamel T u z₂) :
    z₁ = z₂ := by
  have he : z₁ - z₂ = -(linearizedSlopeDuhamel T u (z₁ - z₂)) := by
    calc
      z₁ - z₂ = (linearTrajectory 0 T f - linearizedSlopeDuhamel T u z₁) -
          (linearTrajectory 0 T f - linearizedSlopeDuhamel T u z₂) :=
        congrArg₂ (· - ·) h₁ h₂
      _ = _ := by rw [map_sub]; abel
  have hnorm : ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := calc
    ‖z₁ - z₂‖ = ‖linearizedSlopeDuhamel T u (z₁ - z₂)‖ := by
      conv_lhs => rw [he, norm_neg]
    _ ≤ _ := (norm_linearizedSlopeDuhamel T u (z₁ - z₂)).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z₁ - z₂)]))

/-- The height and slope equations on an admissible step determine the primitive. -/
theorem linearizedHeight_mild_unique (T : ℝ≥0) (u : Trajectory T) (P₀ : H1)
    (P₁ P₂ : C(TimeInterval T, H1))
    (hsmall : 2 * duhamelBound 0 T * ‖u‖ ≤ 1 / 2)
    (z₁ z₂ : Trajectory T)
    (hz₁ : z₁ = linearTrajectory 0 T (h1D1 P₀) - linearizedSlopeDuhamel T u z₁)
    (hz₂ : z₂ = linearTrajectory 0 T (h1D1 P₀) - linearizedSlopeDuhamel T u z₂)
    (h₁ : ∀ t, h1ToL2 (P₁ t) =
       (linearTrajectory 0 T (h1ToL2 P₀) - linearizedHeightDuhamel T u z₁) t)
    (h₂ : ∀ t, h1ToL2 (P₂ t) =
       (linearTrajectory 0 T (h1ToL2 P₀) - linearizedHeightDuhamel T u z₂) t) :
    P₁ = P₂ := by
  have hz := linearizedSlope_mild_unique T u z₁ z₂ _ hsmall hz₁ hz₂
  apply ContinuousMap.ext
  intro t
  exact h1ToL2_injective ((h₁ t).trans (hz ▸ h₂ t).symm)


end KS.Stability
