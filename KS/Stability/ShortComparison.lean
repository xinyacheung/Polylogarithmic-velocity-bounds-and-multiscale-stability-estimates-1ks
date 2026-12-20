module

public import KS.MildSolutions.MildDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Localized difference estimates with the exponential bound at the total time -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def shortComparisonConstant (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) : ℝ :=
  (8 / 5) * smoothingConstant1 * Real.exp (duhamelExponent η * (T : ℝ)) * (‖u‖ + ‖v‖)

theorem shortComparisonConstant_nonneg (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    0 ≤ shortComparisonConstant η T u v :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) smoothingConstant1_pos.le)
    (Real.exp_nonneg _)) (add_nonneg (norm_nonneg u) (norm_nonneg v))

theorem norm_duhamelSquareDifference_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) (r W : ℝ) (hr : 0 < r) (hrt : r ≤ (t : ℝ))
    (hW : ‖trajectoryExtend T u ((t : ℝ) - r) - trajectoryExtend T v ((t : ℝ) - r)‖ ≤ W) :
    ‖duhamelSquareDifference η T u v t r‖ ≤
      smoothingConstant1 * Real.exp (duhamelExponent η * (T : ℝ)) * (‖u‖ + ‖v‖) * W *
        r ^ (-(3 / 8 : ℝ)) := by
  simp only [duhamelSquareDifference, duhamelLagBase_of_pos η T _ _ t r hr,
    duhamelPositiveLag, ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (norm_endpoint1_square_sub_le η
    (positiveTimeOfReal ⟨r, hr⟩).val (positiveTimeOfReal ⟨r, hr⟩).property _ _)
      (Real.exp_nonneg _)).trans
  have hn := mul_le_mul (add_le_add (norm_trajectoryExtend_le T u ((t : ℝ) - r))
    (norm_trajectoryExtend_le T v ((t : ℝ) - r))) hW
    (norm_nonneg _) (add_nonneg (norm_nonneg u) (norm_nonneg v))
  simpa only [positiveTimeOfReal, NNReal.toReal, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left
      (mul_le_mul (weighted_endpoint_exp_le η T t.val r hr.le hrt t.property.2) hn
        (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
        (Real.exp_nonneg _))
      (mul_nonneg smoothingConstant1_pos.le (Real.rpow_nonneg hr.le (-(3 / 8 : ℝ))))

theorem norm_duhamelSquareDifference_le_prefix (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T)
    (u v : Trajectory T) (t : TimeInterval T) (htb : (t : ℝ) ≤ (b : ℝ))
    (r : ℝ) (hr : 0 < r) (hrt : r ≤ (t : ℝ)) :
    ‖duhamelSquareDifference η T u v t r‖ ≤
      smoothingConstant1 * Real.exp (duhamelExponent η * (T : ℝ)) * (‖u‖ + ‖v‖) *
        ‖prefixRestrict hb (u - v)‖ * r ^ (-(3 / 8 : ℝ)) := by
  apply norm_duhamelSquareDifference_le η T u v t r _ hr hrt
  have hmem : (t : ℝ) - r ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨sub_nonneg.mpr hrt, (sub_le_self _ hr.le).trans t.property.2⟩
  simpa only [trajectoryExtend_of_mem T _ ((t : ℝ) - r) hmem] using
    norm_sub_apply_le_prefix hb u v ⟨(t : ℝ) - r, hmem⟩ ((sub_le_self _ hr.le).trans htb)

set_option maxHeartbeats 500000 in
theorem norm_shortIntegral_le (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T)
    (u v : Trajectory T) (t : TimeInterval T) (htb : (t : ℝ) ≤ (b : ℝ))
    (a : ℝ) (ha : 0 ≤ a) (hat : a ≤ (t : ℝ)) :
    ‖∫ r : ℝ in 0..((t : ℝ) - a), duhamelSquareDifference η T u v t r‖ ≤
      shortComparisonConstant η T u v * ((t : ℝ) - a) ^ (5 / 8 : ℝ) *
        ‖prefixRestrict hb (u - v)‖ := by
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr hat)
    (Eventually.of_forall fun r (hr : r ∈ Set.Ioc 0 ((t : ℝ) - a)) =>
      norm_duhamelSquareDifference_le_prefix η hb u v t htb r hr.1
        (hr.2.trans (sub_le_self _ ha)))
    ((intervalIntegrable_singularPower 0 ((t : ℝ) - a)).const_mul
      (smoothingConstant1 * Real.exp (duhamelExponent η * (T : ℝ)) * (‖u‖ + ‖v‖) *
        ‖prefixRestrict hb (u - v)‖))
  rw [intervalIntegral.integral_const_mul] at hnorm
  have hi : (∫ r : ℝ in 0..((t : ℝ) - a), r ^ (-(3 / 8 : ℝ))) =
      (8 / 5 : ℝ) * ((t : ℝ) - a) ^ (5 / 8 : ℝ) :=
    integral_singularPower ⟨(t : ℝ) - a, sub_nonneg.mpr hat⟩
  rw [hi] at hnorm
  simpa only [shortComparisonConstant, mul_assoc, mul_left_comm, mul_comm] using hnorm

theorem norm_mild_sub_apply_le_short (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T)
    (f : L2) (u v : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (hv : IsWeightedMildSolution η T f v)
    (a : ℝ) (ha : 0 ≤ a)
    (hhist : ∀ s : TimeInterval T, (s : ℝ) ≤ a → u s = v s)
    (t : TimeInterval T) (hat : a ≤ (t : ℝ)) (htb : (t : ℝ) ≤ (b : ℝ)) :
    ‖u t - v t‖ ≤ shortComparisonConstant η T u v * ((b : ℝ) - a) ^ (5 / 8 : ℝ) *
      ‖prefixRestrict hb (u - v)‖ := by
  rw [mild_sub_eq_neg_shortIntegral η T f u v hu hv a ha hhist t hat, norm_neg]
  exact (norm_shortIntegral_le η hb u v t htb a ha hat).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hat) (sub_le_sub_right htb a) (by norm_num))
        (shortComparisonConstant_nonneg η T u v)) (norm_nonneg _))

theorem norm_prefix_mild_sub_le (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T)
    (f : L2) (u v : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (hv : IsWeightedMildSolution η T f v)
    (a : ℝ) (ha : 0 ≤ a) (hab : a ≤ (b : ℝ))
    (hhist : ∀ s : TimeInterval T, (s : ℝ) ≤ a → u s = v s) :
    ‖prefixRestrict hb (u - v)‖ ≤
      shortComparisonConstant η T u v * ((b : ℝ) - a) ^ (5 / 8 : ℝ) *
        ‖prefixRestrict hb (u - v)‖ := by
  have hnonneg : 0 ≤ shortComparisonConstant η T u v * ((b : ℝ) - a) ^ (5 / 8 : ℝ) *
      ‖prefixRestrict hb (u - v)‖ :=
    mul_nonneg (mul_nonneg (shortComparisonConstant_nonneg η T u v)
      (Real.rpow_nonneg (sub_nonneg.mpr hab) _)) (norm_nonneg _)
  apply ((prefixRestrict hb (u - v)).norm_le hnonneg).mpr
  intro t
  by_cases ht : (t : ℝ) ≤ a
  · simpa only [prefixRestrict_apply, ContinuousMap.sub_apply, hhist (prefixTime hb t) ht,
      sub_self, norm_zero] using hnonneg
  · exact norm_mild_sub_apply_le_short η hb f u v hu hv a ha hhist (prefixTime hb t)
      (le_of_not_ge ht) t.property.2

theorem mild_eq_on_prefix_of_small (η : ℝ) {b T : ℝ≥0} (hb : b ≤ T)
    (f : L2) (u v : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (hv : IsWeightedMildSolution η T f v)
    (a : ℝ) (ha : 0 ≤ a) (hab : a ≤ (b : ℝ))
    (hhist : ∀ s : TimeInterval T, (s : ℝ) ≤ a → u s = v s)
    (hsmall : shortComparisonConstant η T u v * ((b : ℝ) - a) ^ (5 / 8 : ℝ) ≤ 1 / 2) :
    ∀ t : TimeInterval T, (t : ℝ) ≤ (b : ℝ) → u t = v t := by
  have hnorm := (norm_prefix_mild_sub_le η hb f u v hu hv a ha hab hhist).trans
    (mul_le_mul_of_nonneg_right hsmall (norm_nonneg (prefixRestrict hb (u - v))))
  have hzero : ‖prefixRestrict hb (u - v)‖ = 0 := by
    linarith [norm_nonneg (prefixRestrict hb (u - v))]
  exact (prefixRestrict_eq_iff hb u v).mp
    (sub_eq_zero.mp ((prefixRestrict_sub hb u v).symm.trans (norm_eq_zero.mp hzero)))

end KS
