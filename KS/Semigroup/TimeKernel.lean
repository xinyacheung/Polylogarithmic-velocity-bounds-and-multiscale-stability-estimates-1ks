module

public import KS.Semigroup.EndpointReal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.NormNum

/-! # The actual integrable time singularity and fixed Duhamel constants -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

def duhamelExponent (η : ℝ) : ℝ := |η| + |1 / 2 - η|

theorem duhamelExponent_nonneg (η : ℝ) : 0 ≤ duhamelExponent η :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

def duhamelBound (η : ℝ) (T : ℝ≥0) : ℝ :=
  (8 / 5) * smoothingConstant1 * Real.exp (duhamelExponent η * (T : ℝ)) *
    (T : ℝ) ^ (5 / 8 : ℝ)

theorem intervalIntegrable_singularPower (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => r ^ (-(3 / 8 : ℝ))) volume a b :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem integral_singularPower (t : ℝ≥0) :
    (∫ r : ℝ in 0..(t : ℝ), r ^ (-(3 / 8 : ℝ))) = (8 / 5 : ℝ) * (t : ℝ) ^ (5 / 8 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 8 : ℝ)))]
  norm_num [div_eq_mul_inv, mul_comm]

theorem intervalIntegrable_timeKernel (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => ((t : ℝ) - s) ^ (-(3 / 8 : ℝ))) volume 0 (t : ℝ) := by
  simpa only [sub_zero, sub_self] using ((intervalIntegrable_singularPower 0 t).comp_sub_left t).symm

theorem integral_timeKernel (t : ℝ≥0) :
    (∫ s : ℝ in 0..(t : ℝ), ((t : ℝ) - s) ^ (-(3 / 8 : ℝ))) =
      (8 / 5 : ℝ) * (t : ℝ) ^ (5 / 8 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(3 / 8 : ℝ))) (t : ℝ),
    sub_self, sub_zero, integral_singularPower]

theorem duhamelBound_zero (η : ℝ) : duhamelBound η 0 = 0 := by
  norm_num [duhamelBound]

theorem duhamelBound_nonneg (η : ℝ) (T : ℝ≥0) : 0 ≤ duhamelBound η T :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) smoothingConstant1_pos.le)
    (Real.exp_nonneg _)) (Real.rpow_nonneg (x := (T : ℝ)) T.property _)

theorem continuous_duhamelBound (η : ℝ) : Continuous (duhamelBound η) :=
  (continuous_const.mul ((continuous_const.mul NNReal.continuous_coe).rexp)).mul
    (NNReal.continuous_coe.rpow_const (fun _ => Or.inr (by norm_num)))

theorem tendsto_duhamelBound_zero (η : ℝ) :
    Tendsto (duhamelBound η) (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
  simpa only [duhamelBound_zero] using (continuous_duhamelBound η).tendsto 0

theorem mul_le_abs_mul_bound (c s b : ℝ) (hs : 0 ≤ s) (hsb : s ≤ b) : c * s ≤ |c| * b :=
  (mul_le_mul_of_nonneg_right (le_abs_self c) hs).trans
    (mul_le_mul_of_nonneg_left hsb (abs_nonneg c))

theorem weighted_endpoint_exp_le (η : ℝ) (T : ℝ≥0) (t r : ℝ)
    (hr : 0 ≤ r) (hrt : r ≤ t) (htT : t ≤ (T : ℝ)) :
    Real.exp (η * (t - r)) * Real.exp ((1 / 2 - η) * r) ≤
      Real.exp (duhamelExponent η * (T : ℝ)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  simpa only [duhamelExponent, add_mul] using add_le_add
    (mul_le_abs_mul_bound η (t - r) T (sub_nonneg.mpr hrt) ((sub_le_self t hr).trans htT))
    (mul_le_abs_mul_bound (1 / 2 - η) r T hr (hrt.trans htT))

end KS
