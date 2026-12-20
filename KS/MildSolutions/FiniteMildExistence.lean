module

public import KS.Energy.EnergyContinuation
import Mathlib.Tactic.Ring

/-! # Finite-time existence by the existing truncated time grid -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

def continuationGrid (T τ : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ⟨comparisonGrid T (τ : ℝ) n, comparisonGrid_nonneg T (τ : ℝ) τ.property n⟩

theorem continuationGrid_zero (T τ : ℝ≥0) : continuationGrid T τ 0 = 0 :=
  Subtype.ext (comparisonGrid_zero T (τ : ℝ))

theorem continuationGrid_le (T τ : ℝ≥0) (n : ℕ) : continuationGrid T τ n ≤ T :=
  comparisonGrid_le T (τ : ℝ) n

def continuationStep (T τ : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ⟨comparisonGrid T (τ : ℝ) (n + 1) - comparisonGrid T (τ : ℝ) n,
    sub_nonneg.mpr (comparisonGrid_mono T (τ : ℝ) τ.property n)⟩

theorem continuationStep_le (T τ : ℝ≥0) (n : ℕ) : continuationStep T τ n ≤ τ :=
  comparisonGrid_step_le T (τ : ℝ) τ.property n

theorem continuationGrid_add_step (T τ : ℝ≥0) (n : ℕ) :
    continuationGrid T τ n + continuationStep T τ n = continuationGrid T τ (n + 1) := by
  apply Subtype.ext
  change comparisonGrid T (τ : ℝ) n +
      (comparisonGrid T (τ : ℝ) (n + 1) - comparisonGrid T (τ : ℝ) n) =
    comparisonGrid T (τ : ℝ) (n + 1)
  ring

theorem continuationGrid_reaches (T τ : ℝ≥0) (hτ : 0 < τ) :
    ∃ N : ℕ, continuationGrid T τ N = T := by
  obtain ⟨N, hN⟩ := comparisonGrid_reaches T (τ : ℝ) hτ
  exact ⟨N, Subtype.ext hN⟩

theorem exists_finiteRealMildSolution (T : ℝ≥0) (f : L2) (hf : star f = f) :
    ∃ u : Trajectory T, IsWeightedMildSolution 0 T f u ∧ RealTrajectory T u := by
  let R := energyRadius T f
  let τ := localTime 0 R
  have hτ : 0 < τ := localTime_pos 0 R
  have hgrid : ∀ n : ℕ, ∃ u : Trajectory (continuationGrid T τ n),
      IsWeightedMildSolution 0 (continuationGrid T τ n) f u ∧
        RealTrajectory (continuationGrid T τ n) u := by
    intro n
    induction n with
    | zero =>
      rw [continuationGrid_zero]
      let g : InitialBall R := ⟨f, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using norm_initial_le_energyRadius T f⟩
      let z := localSolution 0 R g
      have hzero : (0 : ℝ≥0) ≤ τ := hτ.le
      exact ⟨prefixRestrict hzero z,
        (localSolution_isWeightedMildSolution 0 R g).prefix 0 hzero g.val z,
        real_prefixRestrict hzero z (real_localSolution 0 R g hf)⟩
    | succ n ih =>
      rw [← continuationGrid_add_step T τ n]
      obtain ⟨u, hu, hreal⟩ := ih
      have htime : continuationGrid T τ n + continuationStep T τ n ≤ T := by
        rw [continuationGrid_add_step]
        exact continuationGrid_le T τ (n + 1)
      obtain ⟨w, hw, hwreal, _⟩ := exists_mildExtension_upTo T (continuationGrid T τ n)
        (continuationStep T τ n) f u hu hreal htime (continuationStep_le T τ n)
      exact ⟨w, hw, hwreal⟩
  obtain ⟨N, hN⟩ := continuationGrid_reaches T τ hτ
  rw [← hN]
  exact hgrid N

end KS
