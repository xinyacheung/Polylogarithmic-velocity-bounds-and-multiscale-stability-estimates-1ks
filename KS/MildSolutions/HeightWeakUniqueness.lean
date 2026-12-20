module

public import KS.MildSolutions.HomogeneousUniqueness
public import KS.HeightEquation
import KS.MildSolutions.MildUniqueness
import Mathlib.Tactic.Abel

/-! # The inverse bridge and uniqueness for the fixed-Schwartz height equation -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

def heightValueTrajectory (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) : Trajectory T :=
  ⟨fun t => h1ToL2 (Φ t), h1ToL2.continuous.comp Φ.continuous⟩

def heightSlopeTrajectory (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) : Trajectory T :=
  ⟨fun t => h1D1 (Φ t), h1D1.continuous.comp Φ.continuous⟩

theorem heightValueTrajectory_apply (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (t : TimeInterval T) :
    heightValueTrajectory T Φ t = h1ToL2 (Φ t) := rfl

theorem heightSlopeTrajectory_apply (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (t : TimeInterval T) :
    heightSlopeTrajectory T Φ t = h1D1 (Φ t) := rfl

theorem trajectoryExtend_heightValueTrajectory (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (s : ℝ) :
    trajectoryExtend T (heightValueTrajectory T Φ) s =
      h1ToL2 (Φ (Set.projIcc 0 (T : ℝ) T.property s)) := rfl

theorem trajectoryExtend_heightSlopeTrajectory (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (s : ℝ) :
    trajectoryExtend T (heightSlopeTrajectory T Φ) s =
      h1D1 (Φ (Set.projIcc 0 (T : ℝ) T.property s)) := rfl

theorem height_initial_of_schwartzIntegral (T : ℝ≥0) (φ₀ : H1) (Φ : C(TimeInterval T, H1))
    (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) : Φ (initialTime T) = φ₀ := by
  apply h1ToL2_injective
  apply l2_eq_of_schwartzTestL2_eq
  intro ψ
  have h := hWP ψ (initialTime T)
  rw [show ((initialTime T : TimeInterval T) : ℝ) = 0 from rfl, intervalIntegral.integral_same] at h
  exact sub_eq_zero.mp h

theorem heightValueTrajectory_eq_formula_of_schwartzIntegral (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) :
    heightValueTrajectory T Φ = heightL2Trajectory T φ₀ (heightSlopeTrajectory T Φ) := by
  let a := heightValueTrajectory T Φ
  let u := heightSlopeTrajectory T Φ
  let A := heightL2Trajectory T φ₀ u
  let w := a - A
  have hH (ψ : Schwartz) (t : TimeInterval T) :
      schwartzTestL2 ψ (w t) =
        ∫ s : ℝ in 0..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T w s) := by
    let θ := schwartzLinear 0 ψ
    let sourceTest := fun s : ℝ =>
      schwartzTestL1 ψ (productL1 (trajectoryExtend T u s) (trajectoryExtend T u s))
    let testedValue := fun s : ℝ => schwartzTestL2 θ (trajectoryExtend T a s) - sourceTest s
    let testedFormula := fun s : ℝ => schwartzTestL2 θ (trajectoryExtend T A s) - sourceTest s
    have hu : Continuous (trajectoryExtend T u) := continuous_trajectoryExtend T u
    have hsource : Continuous sourceTest :=
      (schwartzTestL1 ψ).continuous.comp ((productL1.continuous.comp hu).clm_apply hu)
    have hvalue : IntervalIntegrable testedValue volume 0 (t : ℝ) :=
      (((schwartzTestL2 θ).continuous.comp (continuous_trajectoryExtend T a)).sub hsource).intervalIntegrable
        0 (t : ℝ)
    have hformula : IntervalIntegrable testedFormula volume 0 (t : ℝ) :=
      (((schwartzTestL2 θ).continuous.comp (continuous_trajectoryExtend T A)).sub hsource).intervalIntegrable
        0 (t : ℝ)
    have hwptest : schwartzTestL2 ψ (a t) - schwartzTestL2 ψ (h1ToL2 φ₀) =
        ∫ s : ℝ in 0..(t : ℝ), testedValue s := by
      simpa only [a, testedValue, θ, sourceTest, u, heightValueTrajectory_apply,
        trajectoryExtend_heightValueTrajectory, trajectoryExtend_heightSlopeTrajectory] using hWP ψ t
    have hftest : schwartzTestL2 ψ (A t) - schwartzTestL2 ψ (h1ToL2 φ₀) =
        ∫ s : ℝ in 0..(t : ℝ), testedFormula s :=
      schwartzTestL2_heightFormulaSquare_sub T u (h1ToL2 φ₀) ψ t
    calc
      _ = (schwartzTestL2 ψ (a t) - schwartzTestL2 ψ (h1ToL2 φ₀)) -
          (schwartzTestL2 ψ (A t) - schwartzTestL2 ψ (h1ToL2 φ₀)) := by
        change schwartzTestL2 ψ ((a - A) t) = _
        rw [ContinuousMap.sub_apply, map_sub]
        abel
      _ = ∫ s : ℝ in 0..(t : ℝ), testedValue s - testedFormula s := by
        rw [hwptest, hftest, intervalIntegral.integral_sub hvalue hformula]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s _
        simp only [testedValue, testedFormula, θ, w, trajectoryExtend, Function.comp_apply,
          ContinuousMap.sub_apply, map_sub]
        abel
  have hw := trajectory_eq_zero_of_homogeneous T w hH
  change a - A = 0 at hw
  exact sub_eq_zero.mp hw

theorem heightValue_eq_evolution_sub_duhamel_of_schwartzIntegral (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) (t : TimeInterval T) :
    h1ToL2 (Φ t) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
      heightDuhamelValue T (heightSlopeTrajectory T Φ) t := by
  have h := congrArg (fun A : Trajectory T => A t)
    (heightValueTrajectory_eq_formula_of_schwartzIntegral T φ₀ Φ hWP)
  change heightValueTrajectory T Φ t = heightL2Trajectory T φ₀ (heightSlopeTrajectory T Φ) t at h
  rw [heightValueTrajectory_apply, heightL2Trajectory, ContinuousMap.sub_apply,
    linearTrajectory_apply, heightDuhamelTrajectory_apply] at h
  exact h

theorem heightValue_eq_evolution_sub_originalIntegral_of_schwartzIntegral (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) (t : TimeInterval T) :
    h1ToL2 (Φ t) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
      ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T (heightSlopeTrajectory T Φ) t s := by
  rw [← heightDuhamelValue_eq_originalIntegral]
  exact heightValue_eq_evolution_sub_duhamel_of_schwartzIntegral T φ₀ Φ hWP t

theorem heightSlope_mild_of_schwartzIntegral (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) :
    IsWeightedMildSolution 0 T (h1D1 φ₀) (heightSlopeTrajectory T Φ) := by
  intro t
  rw [← duhamelValue_eq_originalIntegral]
  apply l2_toDistribution_injective
  let u := heightSlopeTrajectory T Φ
  let ι : L2 →L[ℂ] 𝓢'(ℝ, ℂ) := Lp.toTemperedDistributionCLM ℂ volume 2
  let D : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) := lineDerivOpCLM ℂ _ (1 : ℝ)
  have hΦ : ι (u t) = D (ι (h1ToL2 (Φ t))) := h1D1_toDistribution (Φ t)
  have hlinear : D (ι (evolution 0 (timeNNReal t) (h1ToL2 φ₀))) =
      ι (evolution 0 (timeNNReal t) (h1D1 φ₀)) :=
    distribution_derivative_evolution_h1 φ₀ (timeNNReal t)
  have hnonlinear : D (ι (heightDuhamelValue T u t)) = ι (duhamelValue 0 T u u t) :=
    distribution_derivative_heightDuhamelValue T u t
  change ι (u t) = ι (evolution 0 (timeNNReal t) (h1D1 φ₀) - duhamelValue 0 T u u t)
  rw [hΦ, heightValue_eq_evolution_sub_duhamel_of_schwartzIntegral T φ₀ Φ hWP t,
    ι.map_sub, D.map_sub, hlinear, hnonlinear, ← ι.map_sub]

theorem height_unique_of_schwartzIntegral (T : ℝ≥0) (φ₀ : H1) (Φ Ψ : C(TimeInterval T, H1))
    (hΦ : IsHeightSchwartzIntegralSolution T φ₀ Φ) (hΨ : IsHeightSchwartzIntegralSolution T φ₀ Ψ) :
    Φ = Ψ := by
  have hslope := weightedMildSolution_unique 0 T (h1D1 φ₀)
    (heightSlopeTrajectory T Φ) (heightSlopeTrajectory T Ψ)
    (heightSlope_mild_of_schwartzIntegral T φ₀ Φ hΦ)
    (heightSlope_mild_of_schwartzIntegral T φ₀ Ψ hΨ)
  refine ContinuousMap.ext fun t => h1ToL2_injective ?_
  rw [heightValue_eq_evolution_sub_duhamel_of_schwartzIntegral T φ₀ Φ hΦ t,
    heightValue_eq_evolution_sub_duhamel_of_schwartzIntegral T φ₀ Ψ hΨ t, hslope]

theorem existsUnique_finiteHeightSchwartzIntegralSolution (T : ℝ≥0) (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ∃! Φ : C(TimeInterval T, H1), IsHeightSchwartzIntegralSolution T φ₀ Φ := by
  obtain ⟨_, _, _, Φ, _, _, _, _, hΦ⟩ := exists_finiteRealHeightSchwartzIntegralSolution T φ₀ hφ
  exact ⟨Φ, hΦ, fun Ψ hΨ => height_unique_of_schwartzIntegral T φ₀ Ψ Φ hΨ hΦ⟩

end KS
