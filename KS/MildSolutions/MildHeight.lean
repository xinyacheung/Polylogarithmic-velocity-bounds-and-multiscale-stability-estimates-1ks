module

public import KS.Regularity.HeightDerivative
public import KS.Foundations.H1RealLinear
public import KS.MildSolutions.FiniteMildExistence

/-! # Continuous H¹ height recovery on a finite time interval -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

def heightL2Trajectory (T : ℝ≥0) (φ₀ : H1) (u : Trajectory T) : Trajectory T :=
  linearTrajectory 0 T (h1ToL2 φ₀) - heightDuhamelTrajectory T u

theorem distribution_derivative_heightL2Trajectory (T : ℝ≥0) (φ₀ : H1) (f : L2)
    (u : Trajectory T) (hu : IsWeightedMildSolution 0 T f u) (hmatch : h1D1 φ₀ = f)
    (t : TimeInterval T) :
    ∂_{(1 : ℝ)} (heightL2Trajectory T φ₀ u t : 𝓢'(ℝ, ℂ)) = (u t : 𝓢'(ℝ, ℂ)) := by
  have hmild : u t = evolution 0 (timeNNReal t) f - duhamelValue 0 T u u t := by
    rw [duhamelValue_eq_originalIntegral]
    exact hu t
  let ι : L2 →L[ℂ] 𝓢'(ℝ, ℂ) := Lp.toTemperedDistributionCLM ℂ volume 2
  let D : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) := lineDerivOpCLM ℂ _ (1 : ℝ)
  have hlinear : D (ι (evolution 0 (timeNNReal t) (h1ToL2 φ₀))) =
      ι (evolution 0 (timeNNReal t) (h1D1 φ₀)) :=
    distribution_derivative_evolution_h1 φ₀ (timeNNReal t)
  have hnonlinear : D (ι (heightDuhamelValue T u t)) = ι (duhamelValue 0 T u u t) :=
    distribution_derivative_heightDuhamelValue T u t
  rw [heightL2Trajectory, ContinuousMap.sub_apply, linearTrajectory_apply, heightDuhamelTrajectory_apply]
  change D (ι (evolution 0 (timeNNReal t) (h1ToL2 φ₀) - heightDuhamelValue T u t)) = ι (u t)
  rw [ι.map_sub, D.map_sub, hlinear, hnonlinear, hmatch, ← ι.map_sub, ← hmild]

/-- The continuous lift of the actual height formula and the given mild slope. -/
def mildHeightH1Trajectory (T : ℝ≥0) (φ₀ : H1) (f : L2) (u : Trajectory T)
    (_hu : IsWeightedMildSolution 0 T f u) (_hmatch : h1D1 φ₀ = f) : C(TimeInterval T, H1) :=
  h1LiftContinuousMap (heightL2Trajectory T φ₀ u) u

theorem h1ToL2_mildHeightH1Trajectory (T : ℝ≥0) (φ₀ : H1) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (hmatch : h1D1 φ₀ = f) (t : TimeInterval T) :
    h1ToL2 (mildHeightH1Trajectory T φ₀ f u hu hmatch t) = heightL2Trajectory T φ₀ u t :=
  h1ToL2_h1LiftContinuousMap (heightL2Trajectory T φ₀ u) u
    (distribution_derivative_heightL2Trajectory T φ₀ f u hu hmatch) t

theorem h1D1_mildHeightH1Trajectory (T : ℝ≥0) (φ₀ : H1) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (hmatch : h1D1 φ₀ = f) (t : TimeInterval T) :
    h1D1 (mildHeightH1Trajectory T φ₀ f u hu hmatch t) = u t :=
  h1D1_h1LiftContinuousMap (heightL2Trajectory T φ₀ u) u
    (distribution_derivative_heightL2Trajectory T φ₀ f u hu hmatch) t

theorem mildHeightH1Trajectory_initial (T : ℝ≥0) (φ₀ : H1) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (hmatch : h1D1 φ₀ = f) :
    mildHeightH1Trajectory T φ₀ f u hu hmatch (initialTime T) = φ₀ := by
  apply h1ToL2_injective
  rw [h1ToL2_mildHeightH1Trajectory, heightL2Trajectory, ContinuousMap.sub_apply, linearTrajectory_initial,
    heightDuhamelTrajectory_apply, heightDuhamelValue_initial, sub_zero]

theorem mildHeightH1Trajectory_integral (T : ℝ≥0) (φ₀ : H1) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (hmatch : h1D1 φ₀ = f) (t : TimeInterval T) :
    h1ToL2 (mildHeightH1Trajectory T φ₀ f u hu hmatch t) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
      ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T u t s := by
  rw [h1ToL2_mildHeightH1Trajectory, heightL2Trajectory, ContinuousMap.sub_apply, linearTrajectory_apply,
    heightDuhamelTrajectory_apply, heightDuhamelValue_eq_originalIntegral]

theorem star_heightDuhamelLagIntegrand (T : ℝ≥0) (u : Trajectory T) (hreal : RealTrajectory T u)
    (t : TimeInterval T) (r : ℝ) :
    star (heightDuhamelLagIntegrand T u t r) = heightDuhamelLagIntegrand T u t r := by
  simp only [heightDuhamelLagIntegrand, Set.indicator, heightDuhamelLagBase]
  split_ifs
  · simp only [heightDuhamelPositiveLag, star_endpoint0, star_productL1, star_trajectoryExtend T u hreal]
  all_goals rw [← conjugationL2_apply, map_zero]

theorem real_heightDuhamelTrajectory (T : ℝ≥0) (u : Trajectory T) (hreal : RealTrajectory T u) :
    RealTrajectory T (heightDuhamelTrajectory T u) := by
  intro t
  change star (∫ r : ℝ in 0..(T : ℝ), heightDuhamelLagIntegrand T u t r) =
    ∫ r : ℝ in 0..(T : ℝ), heightDuhamelLagIntegrand T u t r
  simpa only [conjugationL2_apply, star_heightDuhamelLagIntegrand T u hreal] using
    (conjugationL2.intervalIntegral_comp_comm (intervalIntegrable_heightDuhamelLagIntegrand T u t)).symm

theorem mildHeightH1Trajectory_real (T : ℝ≥0) (φ₀ : H1) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (hmatch : h1D1 φ₀ = f)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (hreal : RealTrajectory T u) (t : TimeInterval T) :
    star (h1ToL2 (mildHeightH1Trajectory T φ₀ f u hu hmatch t)) =
      h1ToL2 (mildHeightH1Trajectory T φ₀ f u hu hmatch t) := by
  rw [h1ToL2_mildHeightH1Trajectory, heightL2Trajectory, ContinuousMap.sub_apply,
    ← conjugationL2_apply, conjugationL2.map_sub]
  simp only [conjugationL2_apply, real_linearTrajectory 0 T (h1ToL2 φ₀) hφ t,
    real_heightDuhamelTrajectory T u hreal t]

theorem exists_finiteRealHeightTrajectory (T : ℝ≥0) (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ∃ u : Trajectory T,
      IsWeightedMildSolution 0 T (h1D1 φ₀) u ∧ RealTrajectory T u ∧
      ∃ Φ : C(TimeInterval T, H1),
        Φ (initialTime T) = φ₀ ∧
        (∀ t, h1ToL2 (Φ t) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
          ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T u t s) ∧
        (∀ t, h1D1 (Φ t) = u t) ∧
        (∀ t, star (h1ToL2 (Φ t)) = h1ToL2 (Φ t)) := by
  have hf := h1D1_star_fixed φ₀ hφ
  obtain ⟨u, hu, hreal⟩ := exists_finiteRealMildSolution T (h1D1 φ₀) hf
  let Φ := mildHeightH1Trajectory T φ₀ (h1D1 φ₀) u hu rfl
  exact ⟨u, hu, hreal, Φ, mildHeightH1Trajectory_initial T φ₀ (h1D1 φ₀) u hu rfl,
    mildHeightH1Trajectory_integral T φ₀ (h1D1 φ₀) u hu rfl,
    h1D1_mildHeightH1Trajectory T φ₀ (h1D1 φ₀) u hu rfl,
    mildHeightH1Trajectory_real T φ₀ (h1D1 φ₀) u hu rfl hφ hreal⟩

end KS
