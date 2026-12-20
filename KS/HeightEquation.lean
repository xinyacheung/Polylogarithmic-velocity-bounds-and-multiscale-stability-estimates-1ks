module

public import KS.MildSolutions.HeightIntegralPDE
public import KS.MildSolutions.MildHeight

/-! # The fixed-Schwartz time-integral equation for the actual finite mild height -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap
open scoped NNReal

namespace KS

def heightSquareSource (T : ℝ≥0) (u : Trajectory T) : C(TimeInterval T, L1) :=
  ⟨fun t => productL1 (u t) (u t), (productL1.continuous.comp u.continuous).clm_apply u.continuous⟩

theorem coeFn_heightSquareSource (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    (heightSquareSource T u t : ℝ → ℂ) =ᵐ[volume] fun x => u t x * u t x :=
  coeFn_productL1 (u t) (u t)

theorem heightSourceExtend_heightSquareSource (T : ℝ≥0) (u : Trajectory T) (s : ℝ) :
    heightSourceExtend T (heightSquareSource T u) s =
      productL1 (trajectoryExtend T u s) (trajectoryExtend T u s) :=
  rfl

theorem heightSourceIntegrand_heightSquareSource (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) (s : ℝ) :
    heightSourceIntegrand T (heightSquareSource T u) t s = heightDuhamelOriginalIntegrand T u t s := by
  by_cases hs : s < (t : ℝ)
  · rw [heightSourceIntegrand_of_lt T (heightSquareSource T u) t s hs,
      heightSourceExtend_heightSquareSource, heightDuhamelOriginalIntegrand,
      heightDuhamelLagBase_of_pos T u t _ (sub_pos.mpr hs)]
    simp only [heightDuhamelPositiveLag, sub_sub_cancel]
  · have hts := le_of_not_gt hs
    rw [heightSourceIntegrand_of_ge T (heightSquareSource T u) t s hts, heightDuhamelOriginalIntegrand,
      heightDuhamelLagBase_of_nonpos T u t _ (sub_nonpos.mpr hts)]

theorem intervalIntegrable_heightSquareSourceIntegrand (T : ℝ≥0) (u : Trajectory T)
    (t : TimeInterval T) :
    IntervalIntegrable (heightSourceIntegrand T (heightSquareSource T u) t) volume 0 (t : ℝ) := by
  rw [show heightSourceIntegrand T (heightSquareSource T u) t = heightDuhamelOriginalIntegrand T u t
      from funext (heightSourceIntegrand_heightSquareSource T u t)]
  exact intervalIntegrable_heightDuhamelOriginalIntegrand T u t

theorem heightDuhamelTrajectory_eq_sourceIntegral (T : ℝ≥0) (u : Trajectory T) (t : TimeInterval T) :
    heightDuhamelTrajectory T u t =
      ∫ s : ℝ in 0..(t : ℝ), heightSourceIntegrand T (heightSquareSource T u) t s := by
  rw [heightDuhamelTrajectory_apply, heightDuhamelValue_eq_originalIntegral]
  apply intervalIntegral.integral_congr
  intro s _
  exact (heightSourceIntegrand_heightSquareSource T u t s).symm

theorem schwartzTestL2_heightDuhamelTrajectory_sub (T : ℝ≥0) (u : Trajectory T)
    (ψ : Schwartz) (t : TimeInterval T) :
    schwartzTestL2 ψ (heightDuhamelTrajectory T u t) -
        (∫ s : ℝ in 0..(t : ℝ), schwartzTestL1 ψ
          (productL1 (trajectoryExtend T u s) (trajectoryExtend T u s))) =
      ∫ s : ℝ in 0..(t : ℝ),
        schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T (heightDuhamelTrajectory T u) s) := by
  simpa only [heightSourceExtend_heightSquareSource] using
    schwartzTestL2_heightIntegral_sub T (heightSquareSource T u) (heightDuhamelTrajectory T u)
      (intervalIntegrable_heightSquareSourceIntegrand T u) (heightDuhamelTrajectory_eq_sourceIntegral T u) ψ t

theorem schwartzTestL2_heightFormulaSquare_sub (T : ℝ≥0) (u : Trajectory T)
    (a₀ : L2) (ψ : Schwartz) (t : TimeInterval T) :
    schwartzTestL2 ψ ((linearTrajectory 0 T a₀ - heightDuhamelTrajectory T u) t) - schwartzTestL2 ψ a₀ =
      ∫ s : ℝ in 0..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ)
          (trajectoryExtend T (linearTrajectory 0 T a₀ - heightDuhamelTrajectory T u) s) -
        schwartzTestL1 ψ (productL1 (trajectoryExtend T u s) (trajectoryExtend T u s)) := by
  simpa only [heightSourceExtend_heightSquareSource] using
    schwartzTestL2_heightFormula_sub T (heightSquareSource T u) (heightDuhamelTrajectory T u)
      (intervalIntegrable_heightSquareSourceIntegrand T u) (heightDuhamelTrajectory_eq_sourceIntegral T u) a₀ ψ t

/-- The height equation integrated in time against every fixed spatial Schwartz test. -/
def IsHeightSchwartzIntegralSolution (T : ℝ≥0) (φ₀ : H1) (Φ : C(TimeInterval T, H1)) : Prop :=
  ∀ (ψ : Schwartz) (t : TimeInterval T),
    schwartzTestL2 ψ (h1ToL2 (Φ t)) - schwartzTestL2 ψ (h1ToL2 φ₀) =
      ∫ s : ℝ in 0..(t : ℝ),
        let U := Φ (Set.projIcc 0 (T : ℝ) T.property s)
        schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 U) -
          schwartzTestL1 ψ (productL1 (h1D1 U) (h1D1 U))

theorem heightSchwartzIntegralSolution_of_projections (T : ℝ≥0) (φ₀ : H1)
    (u : Trajectory T) (Φ : C(TimeInterval T, H1))
    (h₀ : ∀ t, h1ToL2 (Φ t) = heightL2Trajectory T φ₀ u t)
    (h₁ : ∀ t, h1D1 (Φ t) = u t) : IsHeightSchwartzIntegralSolution T φ₀ Φ := by
  intro ψ t
  have hFormula : schwartzTestL2 ψ (heightL2Trajectory T φ₀ u t) - schwartzTestL2 ψ (h1ToL2 φ₀) =
      ∫ s : ℝ in 0..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ)
          (trajectoryExtend T (heightL2Trajectory T φ₀ u) s) -
        schwartzTestL1 ψ (productL1 (trajectoryExtend T u s) (trajectoryExtend T u s)) :=
    schwartzTestL2_heightFormulaSquare_sub T u (h1ToL2 φ₀) ψ t
  rw [h₀ t, hFormula]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [trajectoryExtend, Function.comp_apply, h₀, h₁]

theorem mildHeightH1Trajectory_schwartzIntegral (T : ℝ≥0) (φ₀ : H1) (f : L2)
    (u : Trajectory T) (hu : IsWeightedMildSolution 0 T f u) (hmatch : h1D1 φ₀ = f) :
    mildHeightH1Trajectory T φ₀ f u hu hmatch (initialTime T) = φ₀ ∧
      IsHeightSchwartzIntegralSolution T φ₀ (mildHeightH1Trajectory T φ₀ f u hu hmatch) :=
  ⟨mildHeightH1Trajectory_initial T φ₀ f u hu hmatch,
    heightSchwartzIntegralSolution_of_projections T φ₀ u (mildHeightH1Trajectory T φ₀ f u hu hmatch)
      (h1ToL2_mildHeightH1Trajectory T φ₀ f u hu hmatch)
      (h1D1_mildHeightH1Trajectory T φ₀ f u hu hmatch)⟩

theorem exists_finiteRealHeightSchwartzIntegralSolution (T : ℝ≥0) (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ∃ u : Trajectory T,
      IsWeightedMildSolution 0 T (h1D1 φ₀) u ∧ RealTrajectory T u ∧
      ∃ Φ : C(TimeInterval T, H1),
        Φ (initialTime T) = φ₀ ∧
        (∀ t, h1ToL2 (Φ t) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
          ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T u t s) ∧
        (∀ t, h1D1 (Φ t) = u t) ∧
        (∀ t, star (h1ToL2 (Φ t)) = h1ToL2 (Φ t)) ∧
        IsHeightSchwartzIntegralSolution T φ₀ Φ := by
  obtain ⟨u, hu, hreal, Φ, hinit, hRep, h₁, hrealΦ⟩ := exists_finiteRealHeightTrajectory T φ₀ hφ
  have h₀ (t : TimeInterval T) : h1ToL2 (Φ t) = heightL2Trajectory T φ₀ u t := by
    rw [hRep t, heightL2Trajectory, ContinuousMap.sub_apply, linearTrajectory_apply,
      heightDuhamelTrajectory_apply, heightDuhamelValue_eq_originalIntegral]
  exact ⟨u, hu, hreal, Φ, hinit, hRep, h₁, hrealΦ,
    heightSchwartzIntegralSolution_of_projections T φ₀ u Φ h₀ h₁⟩

end KS
