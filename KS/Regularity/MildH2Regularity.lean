module

public import KS.Semigroup.H2LinearSmoothing
public import KS.Regularity.H2Duhamel
public import KS.MildSolutions.LocalSolution

/-! # Continuous H² lifts of the same L² mild trajectory -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

def mildH2TrajectoryFrom (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ) (f : L2) (u : Trajectory T) :
    C(Set.Icc (δ : ℝ) (T : ℝ), H2) :=
  linearH2TrajectoryFrom η δ T hδ f - (duhamelH2 η T u u).comp (includeTimeIntervalFrom δ T)

theorem h2ToL2_mildH2TrajectoryFrom (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    h2ToL2 (mildH2TrajectoryFrom η δ T hδ f u t) = u (includeTimeIntervalFrom δ T t) := by
  simpa only [mildH2TrajectoryFrom, ContinuousMap.sub_apply, ContinuousMap.comp_apply, map_sub,
    h2ToL2_linearH2TrajectoryFrom, h2ToL2_duhamelH2_eq_originalIntegral] using
    (hu (includeTimeIntervalFrom δ T t)).symm

theorem mildH2TrajectoryFrom_overlap (η : ℝ) (δ₁ δ₂ T : ℝ≥0) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t₁ : Set.Icc (δ₁ : ℝ) (T : ℝ)) (t₂ : Set.Icc (δ₂ : ℝ) (T : ℝ))
    (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    mildH2TrajectoryFrom η δ₁ T h₁ f u t₁ = mildH2TrajectoryFrom η δ₂ T h₂ f u t₂ :=
  h2ToL2_injective (calc
    _ = u (includeTimeIntervalFrom δ₁ T t₁) := h2ToL2_mildH2TrajectoryFrom η δ₁ T h₁ f u hu t₁
    _ = u (includeTimeIntervalFrom δ₂ T t₂) := congrArg u (Subtype.ext ht)
    _ = _ := (h2ToL2_mildH2TrajectoryFrom η δ₂ T h₂ f u hu t₂).symm)

def mildH2Trajectory (η : ℝ) (T : ℝ≥0) (U₀ : H2) (u : Trajectory T) : H2Trajectory T :=
  ⟨fun t => evolutionH2 η (timeNNReal t) U₀ - duhamelH2 η T u u t,
    ((continuous_evolutionH2 η U₀).comp (continuous_timeNNReal T)).sub
      (duhamelH2 η T u u).continuous⟩

theorem mildH2Trajectory_apply (η : ℝ) (T : ℝ≥0) (U₀ : H2) (u : Trajectory T) (t : TimeInterval T) :
    mildH2Trajectory η T U₀ u t = evolutionH2 η (timeNNReal t) U₀ - duhamelH2 η T u u t := rfl

theorem h2ToL2_mildH2Trajectory (η : ℝ) (T : ℝ≥0) (U₀ : H2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T (h2ToL2 U₀) u) (t : TimeInterval T) :
    h2ToL2 (mildH2Trajectory η T U₀ u t) = u t := by
  simpa only [mildH2Trajectory_apply, map_sub, h2ToL2_evolutionH2,
    h2ToL2_duhamelH2_eq_originalIntegral] using (hu t).symm

theorem mildH2Trajectory_initial (η : ℝ) (T : ℝ≥0) (U₀ : H2) (u : Trajectory T) :
    mildH2Trajectory η T U₀ u (initialTime T) = U₀ := by
  rw [mildH2Trajectory_apply, show timeNNReal (initialTime T) = 0 from rfl,
    evolutionH2_zero_apply, duhamelH2_initial, sub_zero]

theorem h2N2_mildH2Trajectory_le (η : ℝ) (T : ℝ≥0) (U₀ : H2) (u : Trajectory T)
    (t : TimeInterval T) :
    h2N2 (mildH2Trajectory η T U₀ u t) ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) * h2N2 U₀ +
      h2EndpointTimeBound η (timeNNReal t) * ‖u‖ ^ 2 :=
  calc
    h2N2 (mildH2Trajectory η T U₀ u t) =
        ‖h2Jphys (evolutionH2 η (timeNNReal t) U₀) - h2Jphys (duhamelH2 η T u u t)‖ := by
      simp only [mildH2Trajectory_apply, h2N2, map_sub]
    _ ≤ h2N2 (evolutionH2 η (timeNNReal t) U₀) + h2N2 (duhamelH2 η T u u t) :=
      norm_sub_le _ _
    _ ≤ Real.exp ((1 / 4 - η) * (timeNNReal t : ℝ)) * h2N2 U₀ +
        h2EndpointTimeBound η (timeNNReal t) * (‖u‖ * ‖u‖) :=
      add_le_add (h2N2_evolutionH2_le η (timeNNReal t) U₀) (h2N2_duhamelH2_le η T u u t)
    _ = _ := by rw [pow_two, show (timeNNReal t : ℝ) = (t : ℝ) from rfl]

theorem mildH2Trajectory_restrict_eq (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ)
    (U₀ : H2) (u : Trajectory T) (hu : IsWeightedMildSolution η T (h2ToL2 U₀) u) :
    (mildH2Trajectory η T U₀ u).comp (includeTimeIntervalFrom δ T) =
      mildH2TrajectoryFrom η δ T hδ (h2ToL2 U₀) u :=
  ContinuousMap.ext fun t => h2ToL2_injective
    ((h2ToL2_mildH2Trajectory η T U₀ u hu (includeTimeIntervalFrom δ T t)).trans
      (h2ToL2_mildH2TrajectoryFrom η δ T hδ (h2ToL2 U₀) u hu t).symm)

end KS
