module

public import KS.Foundations.H3Characterization
public import KS.Regularity.MildH2Regularity
public import KS.MildSolutions.MildHeight

/-! # Recovery of the same mild height as a continuous H³ trajectory on the closed window -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

/-- The original height formula, lifted with the original H² trajectory of the slope. -/
def mildH3HeightTrajectory (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T) : C(TimeInterval T, H3) :=
  h3LiftContinuousMap (heightL2Trajectory T (h3ToH1 Φ₀) u)
    (mildH2Trajectory 0 T (h3D1ToH2 Φ₀) u)

theorem mildH3HeightTrajectory_initial (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T) :
    mildH3HeightTrajectory T Φ₀ u (initialTime T) = Φ₀ := by
  change h3GraphLift (heightL2Trajectory T (h3ToH1 Φ₀) u (initialTime T),
    mildH2Trajectory 0 T (h3D1ToH2 Φ₀) u (initialTime T)) = Φ₀
  rw [heightL2Trajectory, ContinuousMap.sub_apply, linearTrajectory_initial,
    heightDuhamelTrajectory_apply, heightDuhamelValue_initial, sub_zero, mildH2Trajectory_initial]
  exact h3GraphLift_h3ToL2_h3D1ToH2 Φ₀

theorem distribution_derivative_mildH3Height_components (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 Φ₀)) u) (t : TimeInterval T) :
    ∂_{(1 : ℝ)} (heightL2Trajectory T (h3ToH1 Φ₀) u t : 𝓢'(ℝ, ℂ)) =
      (h2ToL2 (mildH2Trajectory 0 T (h3D1ToH2 Φ₀) u t) : 𝓢'(ℝ, ℂ)) := by
  rw [h2ToL2_mildH2Trajectory 0 T (h3D1ToH2 Φ₀) u hu t]
  exact distribution_derivative_heightL2Trajectory T (h3ToH1 Φ₀) (h2ToL2 (h3D1ToH2 Φ₀))
    u hu (h1D1_h3ToH1 Φ₀) t

theorem h3ToL2_mildH3HeightTrajectory (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 Φ₀)) u) (t : TimeInterval T) :
    h3ToL2 (mildH3HeightTrajectory T Φ₀ u t) = heightL2Trajectory T (h3ToH1 Φ₀) u t :=
  h3ToL2_h3LiftContinuousMap (heightL2Trajectory T (h3ToH1 Φ₀) u)
    (mildH2Trajectory 0 T (h3D1ToH2 Φ₀) u) (distribution_derivative_mildH3Height_components T Φ₀ u hu) t

theorem h3D1ToH2_mildH3HeightTrajectory (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 Φ₀)) u) (t : TimeInterval T) :
    h3D1ToH2 (mildH3HeightTrajectory T Φ₀ u t) = mildH2Trajectory 0 T (h3D1ToH2 Φ₀) u t :=
  h3D1ToH2_h3LiftContinuousMap (heightL2Trajectory T (h3ToH1 Φ₀) u)
    (mildH2Trajectory 0 T (h3D1ToH2 Φ₀) u) (distribution_derivative_mildH3Height_components T Φ₀ u hu) t

theorem h2ToL2_h3D1ToH2_mildH3HeightTrajectory (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 Φ₀)) u) (t : TimeInterval T) :
    h2ToL2 (h3D1ToH2 (mildH3HeightTrajectory T Φ₀ u t)) = u t :=
  (congrArg h2ToL2 (h3D1ToH2_mildH3HeightTrajectory T Φ₀ u hu t)).trans
    (h2ToL2_mildH2Trajectory 0 T (h3D1ToH2 Φ₀) u hu t)

theorem mildH3HeightTrajectory_integral (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 Φ₀)) u) (t : TimeInterval T) :
    h3ToL2 (mildH3HeightTrajectory T Φ₀ u t) = evolution 0 (timeNNReal t) (h3ToL2 Φ₀) -
      ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T u t s := by
  change h3ToL2 (mildH3HeightTrajectory T Φ₀ u t) =
    evolution 0 (timeNNReal t) (h1ToL2 (h3ToH1 Φ₀)) - _
  rw [h3ToL2_mildH3HeightTrajectory T Φ₀ u hu t, heightL2Trajectory, ContinuousMap.sub_apply,
    linearTrajectory_apply, heightDuhamelTrajectory_apply, heightDuhamelValue_eq_originalIntegral]

theorem h3ToH1_mildH3HeightTrajectory (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 Φ₀)) u) (t : TimeInterval T) :
    h3ToH1 (mildH3HeightTrajectory T Φ₀ u t) =
      mildHeightH1Trajectory T (h3ToH1 Φ₀) (h2ToL2 (h3D1ToH2 Φ₀)) u hu (h1D1_h3ToH1 Φ₀) t :=
  h1ToL2_injective ((h3ToL2_mildH3HeightTrajectory T Φ₀ u hu t).trans
    (h1ToL2_mildHeightH1Trajectory T (h3ToH1 Φ₀) (h2ToL2 (h3D1ToH2 Φ₀))
      u hu (h1D1_h3ToH1 Φ₀) t).symm)

theorem h3ToH1_comp_mildH3HeightTrajectory (T : ℝ≥0) (Φ₀ : H3) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 Φ₀)) u) :
    (⟨h3ToH1, h3ToH1.continuous⟩ : C(H3, H1)).comp (mildH3HeightTrajectory T Φ₀ u) =
      mildHeightH1Trajectory T (h3ToH1 Φ₀) (h2ToL2 (h3D1ToH2 Φ₀)) u hu (h1D1_h3ToH1 Φ₀) :=
  ContinuousMap.ext fun t => h3ToH1_mildH3HeightTrajectory T Φ₀ u hu t

end KS
