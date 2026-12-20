module

public import KS.Energy.MildEnergyDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The weighted L² energy on a closed existence interval -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

def weightedMildEnergy (η : ℝ) (T : ℝ≥0) (u : Trajectory T) (t : ℝ) : ℝ :=
  Real.exp (2 * (η - 1 / 4) * t) * mildEnergy T u t

theorem continuous_weightedMildEnergy (η : ℝ) (T : ℝ≥0) (u : Trajectory T) :
    Continuous (weightedMildEnergy η T u) :=
  (continuous_const.mul continuous_id).rexp.mul (continuous_mildEnergy T u)

theorem IsWeightedMildSolution.hasDerivAt_weightedMildEnergy_nonpos (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) (hreal : RealTrajectory T u)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (T : ℝ)) :
    ∃ d : ℝ, HasDerivAt (weightedMildEnergy η T u) d t ∧ d ≤ 0 := by
  obtain ⟨d, hd, hle⟩ := hu.hasDerivAt_mildEnergy_le η T f u hreal t ht
  have hweight := (hasDerivAt_const_mul (x := t) (2 * (η - 1 / 4))).exp
  have hdnonpos : 2 * (η - 1 / 4) * mildEnergy T u t + d ≤ 0 := by
    nlinarith only [hle]
  refine ⟨_, hweight.mul hd, ?_⟩
  calc
    _ = Real.exp (2 * (η - 1 / 4) * t) * (2 * (η - 1 / 4) * mildEnergy T u t + d) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hdnonpos

theorem IsWeightedMildSolution.antitoneOn_weightedMildEnergy (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) (hreal : RealTrajectory T u) :
    AntitoneOn (weightedMildEnergy η T u) (Set.Icc (0 : ℝ) (T : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (T : ℝ))
    (continuous_weightedMildEnergy η T u).continuousOn ?_ ?_
  · rw [interior_Icc]
    intro t ht
    obtain ⟨_, hd, _⟩ := hu.hasDerivAt_weightedMildEnergy_nonpos η T f u hreal t ht
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d, hd, hle⟩ := hu.hasDerivAt_weightedMildEnergy_nonpos η T f u hreal t ht
    rw [hd.deriv]
    exact hle

theorem IsWeightedMildSolution.weightedMildEnergy_zero (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) :
    weightedMildEnergy η T u 0 = ‖f‖ ^ 2 := by
  have hinit : trajectoryExtend T u 0 = f :=
    (trajectoryExtend_of_mem T u 0 ⟨le_rfl, T.property⟩).trans (hu.initial η T f u)
  rw [weightedMildEnergy, mildEnergy, hinit, mul_zero, Real.exp_zero, one_mul]

theorem IsWeightedMildSolution.norm_sq_le_exp (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) (hreal : RealTrajectory T u)
    (t : TimeInterval T) :
    ‖u t‖ ^ 2 ≤ Real.exp (2 * (1 / 4 - η) * (t : ℝ)) * ‖f‖ ^ 2 := by
  have hbound := (hu.antitoneOn_weightedMildEnergy η T f u hreal)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) from ⟨le_rfl, T.property⟩) t.property t.property.1
  rw [hu.weightedMildEnergy_zero η T f u, weightedMildEnergy, mildEnergy,
    trajectoryExtend_of_mem T u (t : ℝ) t.property] at hbound
  have hcancel : Real.exp (2 * (1 / 4 - η) * (t : ℝ)) * Real.exp (2 * (η - 1 / 4) * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show 2 * (1 / 4 - η) * (t : ℝ) + 2 * (η - 1 / 4) * (t : ℝ) = 0 by ring,
      Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (2 * (1 / 4 - η) * (t : ℝ))).le
  simpa only [← mul_assoc, hcancel, one_mul] using hmul

theorem IsWeightedMildSolution.norm_le_exp (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) (hreal : RealTrajectory T u)
    (t : TimeInterval T) :
    ‖u t‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  calc
    ‖u t‖ ^ 2 ≤ Real.exp (2 * (1 / 4 - η) * (t : ℝ)) * ‖f‖ ^ 2 :=
      hu.norm_sq_le_exp η T f u hreal t
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul ((1 / 4 - η) * (t : ℝ)) 2]
      norm_num [mul_assoc]

theorem norm_localSolution_le_exp (η : ℝ) (R₀ : ℝ≥0) (f : InitialBall R₀)
    (hf : star f.val = f.val) (t : TimeInterval (localTime η R₀)) :
    ‖localSolution η R₀ f t‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) * ‖f.val‖ :=
  (localSolution_isWeightedMildSolution η R₀ f).norm_le_exp η (localTime η R₀) f.val
    (localSolution η R₀ f) (real_localSolution η R₀ f hf) t

end KS
