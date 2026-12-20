module

public import KS.MildSolutions.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Actual differences of mild equations and cancellation of the shared history -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def duhamelSquareDifference (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r : ℝ) : L2 :=
  duhamelLagBase η T u u t r - duhamelLagBase η T v v t r

theorem intervalIntegrable_duhamelSquareDifference (η : ℝ) (T : ℝ≥0)
    (u v : Trajectory T) (t : TimeInterval T) :
    IntervalIntegrable (duhamelSquareDifference η T u v t) volume 0 (t : ℝ) :=
  (intervalIntegrable_duhamelLagBase η T u u t).sub
    (intervalIntegrable_duhamelLagBase η T v v t)

theorem IsWeightedMildSolution.lag (η : ℝ) (T : ℝ≥0) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t : TimeInterval T) :
    u t = evolution η (timeNNReal t) f -
      ∫ r : ℝ in 0..(t : ℝ), duhamelLagBase η T u u t r := by
  simpa only [mildMap, ContinuousMap.sub_apply, duhamel_apply, duhamelTrajectory_apply,
    linearTrajectory_apply, duhamelValue_eq_lagIntegral] using
      (congrArg (fun w : Trajectory T => w t) ((isWeightedMildSolution_iff η T f u).mp hu)).symm

theorem intervalIntegrable_duhamelSquareDifference_subinterval (η : ℝ) (T : ℝ≥0)
    (u v : Trajectory T) (t : TimeInterval T) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ (t : ℝ)) :
    IntervalIntegrable (duhamelSquareDifference η T u v t) volume a b := by
  apply (intervalIntegrable_duhamelSquareDifference η T u v t).mono_set
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le t.property.1]
  exact Set.Icc_subset_Icc ha hbt

theorem mild_sub_eq_neg_integral (η : ℝ) (T : ℝ≥0) (f : L2) (u v : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (hv : IsWeightedMildSolution η T f v)
    (t : TimeInterval T) :
    u t - v t = -(∫ r : ℝ in 0..(t : ℝ), duhamelSquareDifference η T u v t r) := by
  rw [hu.lag η T f u t, hv.lag η T f v t]
  simp only [duhamelSquareDifference,
    intervalIntegral.integral_sub (intervalIntegrable_duhamelLagBase η T u u t)
      (intervalIntegrable_duhamelLagBase η T v v t)]
  abel

theorem duhamelSquareDifference_eq_zero_of_history (η : ℝ) (T : ℝ≥0)
    (u v : Trajectory T) (a : ℝ)
    (hhist : ∀ s : TimeInterval T, (s : ℝ) ≤ a → u s = v s)
    (t : TimeInterval T) (r : ℝ) (hr : 0 < r) (hrt : r ≤ (t : ℝ))
    (hs : (t : ℝ) - r ≤ a) : duhamelSquareDifference η T u v t r = 0 := by
  have hmem : (t : ℝ) - r ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨sub_nonneg.mpr hrt, (sub_le_self _ hr.le).trans t.property.2⟩
  simp only [duhamelSquareDifference, duhamelLagBase_of_pos η T _ _ t r hr,
    duhamelPositiveLag, trajectoryExtend_of_mem T _ ((t : ℝ) - r) hmem,
    hhist ⟨(t : ℝ) - r, hmem⟩ hs, sub_self]

theorem integral_duhamelSquareDifference_history (η : ℝ) (T : ℝ≥0)
    (u v : Trajectory T) (a : ℝ) (ha : 0 ≤ a)
    (hhist : ∀ s : TimeInterval T, (s : ℝ) ≤ a → u s = v s)
    (t : TimeInterval T) (hat : a ≤ (t : ℝ)) :
    (∫ r : ℝ in ((t : ℝ) - a)..(t : ℝ), duhamelSquareDifference η T u v t r) = 0 := by
  have hzero : Set.EqOn (duhamelSquareDifference η T u v t) (fun _ => 0)
      (Set.Ioo ((t : ℝ) - a) (t : ℝ)) := fun r hr =>
    duhamelSquareDifference_eq_zero_of_history η T u v a hhist t r
      ((sub_nonneg.mpr hat).trans_lt hr.1) hr.2.le (by linarith [hr.1])
  exact (intervalIntegral.integral_congr_Ioo_of_le (sub_le_self _ ha) hzero).trans
    intervalIntegral.integral_zero

theorem mild_sub_eq_neg_shortIntegral (η : ℝ) (T : ℝ≥0) (f : L2) (u v : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (hv : IsWeightedMildSolution η T f v)
    (a : ℝ) (ha : 0 ≤ a)
    (hhist : ∀ s : TimeInterval T, (s : ℝ) ≤ a → u s = v s)
    (t : TimeInterval T) (hat : a ≤ (t : ℝ)) :
    u t - v t = -(∫ r : ℝ in 0..((t : ℝ) - a), duhamelSquareDifference η T u v t r) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_duhamelSquareDifference_subinterval η T u v t 0 ((t : ℝ) - a)
      le_rfl (sub_nonneg.mpr hat) (sub_le_self _ ha))
    (intervalIntegrable_duhamelSquareDifference_subinterval η T u v t ((t : ℝ) - a) t
      (sub_nonneg.mpr hat) (sub_le_self _ ha) le_rfl)
  rw [integral_duhamelSquareDifference_history η T u v a ha hhist t hat, add_zero] at hsplit
  exact (mild_sub_eq_neg_integral η T f u v hu hv t).trans (congrArg Neg.neg hsplit.symm)

end KS
