module

public import KS.MildSolutions.MildMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # One positive time and radius for a common L² initial-data ball -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def localRadius (η : ℝ) (R₀ : ℝ≥0) : ℝ :=
  2 * Real.exp (|1 / 4 - η|) * ((R₀ : ℝ) + 1)

theorem localRadius_pos (η : ℝ) (R₀ : ℝ≥0) : 0 < localRadius η R₀ := by
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (add_pos_of_nonneg_of_pos R₀.property zero_lt_one)

theorem exists_localTime (η : ℝ) (R₀ : ℝ≥0) :
    ∃ T : ℝ≥0, 0 < T ∧ T ≤ 1 ∧ duhamelBound η T * localRadius η R₀ ≤ 1 / 4 := by
  have hlim : Tendsto (fun T => duhamelBound η T * localRadius η R₀) (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_duhamelBound_zero η).mul_const (localRadius η R₀)
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨⟨min (ε / 2) 1, (lt_min (half_pos hε) zero_lt_one).le⟩,
    lt_min (half_pos hε) zero_lt_one, min_le_right _ _, ?_⟩
  apply (hbound ?_).le
  change dist (min (ε / 2) (1 : ℝ)) (0 : ℝ) < ε
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (half_pos hε).le zero_le_one)] using
    (min_le_left (ε / 2) (1 : ℝ)).trans_lt (half_lt_self hε)

/-- Selected before the initial datum; all data in the same ball use this one time. -/
def localTime (η : ℝ) (R₀ : ℝ≥0) : ℝ≥0 := Classical.choose (exists_localTime η R₀)

theorem localTime_pos (η : ℝ) (R₀ : ℝ≥0) : 0 < localTime η R₀ :=
  (Classical.choose_spec (exists_localTime η R₀)).1

theorem localTime_le_one (η : ℝ) (R₀ : ℝ≥0) : localTime η R₀ ≤ 1 :=
  (Classical.choose_spec (exists_localTime η R₀)).2.1

theorem localTime_small (η : ℝ) (R₀ : ℝ≥0) :
    duhamelBound η (localTime η R₀) * localRadius η R₀ ≤ 1 / 4 :=
  (Classical.choose_spec (exists_localTime η R₀)).2.2

theorem linearTrajectoryBound_le_exp (η : ℝ) (T : ℝ≥0) (hT : T ≤ 1) :
    linearTrajectoryBound η T ≤ Real.exp |1 / 4 - η| := by
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg _) (show (T : ℝ) ≤ 1 from hT))

theorem exp_mul_initialRadius_le_half (η : ℝ) (R₀ : ℝ≥0) :
    Real.exp |1 / 4 - η| * (R₀ : ℝ) ≤ localRadius η R₀ / 2 := by
  unfold localRadius
  nlinarith [Real.exp_pos |1 / 4 - η|]

theorem local_linear_bound (η : ℝ) (R₀ : ℝ≥0) (f : L2) (hf : ‖f‖ ≤ (R₀ : ℝ)) :
    linearTrajectoryBound η (localTime η R₀) * ‖f‖ ≤ localRadius η R₀ / 2 :=
  (mul_le_mul (linearTrajectoryBound_le_exp η _ (localTime_le_one η R₀)) hf
    (norm_nonneg f) (Real.exp_nonneg _)).trans (exp_mul_initialRadius_le_half η R₀)

theorem local_quadratic_bound (η : ℝ) (R₀ : ℝ≥0) :
    duhamelBound η (localTime η R₀) * localRadius η R₀ ^ 2 ≤ localRadius η R₀ / 4 := by
  nlinarith [mul_le_mul_of_nonneg_right (localTime_small η R₀) (localRadius_pos η R₀).le]

theorem local_lipschitz_coefficient_le_half (η : ℝ) (R₀ : ℝ≥0) (x y : ℝ)
    (hx : x ≤ localRadius η R₀) (hy : y ≤ localRadius η R₀) :
    duhamelBound η (localTime η R₀) * (x + y) ≤ 1 / 2 := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hx hy) (duhamelBound_nonneg η (localTime η R₀))
  nlinarith [localTime_small η R₀]

end KS
