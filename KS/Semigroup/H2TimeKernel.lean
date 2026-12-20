module

public import KS.Semigroup.H2Endpoint
public import KS.Semigroup.TimeKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrable scalar time control for the H² endpoint -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

theorem intervalIntegrable_sevenEighthsPower (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => r ^ (-(7 / 8 : ℝ))) volume a b :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem integral_sevenEighthsPower (t : ℝ≥0) :
    (∫ r : ℝ in 0..(t : ℝ), r ^ (-(7 / 8 : ℝ))) = 8 * (t : ℝ) ^ (1 / 8 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(7 / 8 : ℝ)))]
  norm_num [div_eq_mul_inv, mul_comm]

def h2EndpointSingularKernel (r : ℝ) : ℝ :=
  smoothingConstant1 * r ^ (-(3 / 8 : ℝ)) + smoothingConstant3 * r ^ (-(7 / 8 : ℝ))

theorem h2EndpointSingularKernel_nonneg (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ h2EndpointSingularKernel r :=
  add_nonneg (mul_nonneg smoothingConstant1_pos.le (Real.rpow_nonneg hr _))
    (mul_nonneg smoothingConstant3_pos.le (Real.rpow_nonneg hr _))

theorem intervalIntegrable_h2EndpointSingularKernel (a b : ℝ) :
    IntervalIntegrable h2EndpointSingularKernel volume a b := by
  simpa only [h2EndpointSingularKernel, Pi.add_apply] using!
    ((intervalIntegrable_singularPower a b).const_mul smoothingConstant1).add
      ((intervalIntegrable_sevenEighthsPower a b).const_mul smoothingConstant3)

theorem integral_h2EndpointSingularKernel (t : ℝ≥0) :
    (∫ r : ℝ in 0..(t : ℝ), h2EndpointSingularKernel r) =
      (8 / 5) * smoothingConstant1 * (t : ℝ) ^ (5 / 8 : ℝ) +
        8 * smoothingConstant3 * (t : ℝ) ^ (1 / 8 : ℝ) := by
  change (∫ r : ℝ in 0..(t : ℝ), smoothingConstant1 * r ^ (-(3 / 8 : ℝ)) +
    smoothingConstant3 * r ^ (-(7 / 8 : ℝ))) = _
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_singularPower 0 t).const_mul smoothingConstant1)
    ((intervalIntegrable_sevenEighthsPower 0 t).const_mul smoothingConstant3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_singularPower, integral_sevenEighthsPower]
  ring

theorem intervalIntegrable_h2EndpointTimeKernel (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => h2EndpointSingularKernel ((t : ℝ) - s)) volume 0 (t : ℝ) := by
  simpa only [sub_zero, sub_self] using
    ((intervalIntegrable_h2EndpointSingularKernel 0 t).comp_sub_left t).symm

theorem integral_h2EndpointTimeKernel (t : ℝ≥0) :
    (∫ s : ℝ in 0..(t : ℝ), h2EndpointSingularKernel ((t : ℝ) - s)) =
      (8 / 5) * smoothingConstant1 * (t : ℝ) ^ (5 / 8 : ℝ) +
        8 * smoothingConstant3 * (t : ℝ) ^ (1 / 8 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left h2EndpointSingularKernel (t : ℝ),
    sub_self, sub_zero, integral_h2EndpointSingularKernel]

def h2EndpointTimeBound (η : ℝ) (T : ℝ≥0) : ℝ :=
  Real.exp (duhamelExponent η * (T : ℝ)) *
    ((8 / 5) * smoothingConstant1 * (T : ℝ) ^ (5 / 8 : ℝ) +
      8 * smoothingConstant3 * (T : ℝ) ^ (1 / 8 : ℝ))

theorem h2EndpointTimeBound_zero (η : ℝ) : h2EndpointTimeBound η 0 = 0 := by
  norm_num [h2EndpointTimeBound]

theorem h2EndpointTimeBound_nonneg (η : ℝ) (T : ℝ≥0) : 0 ≤ h2EndpointTimeBound η T := by
  exact mul_nonneg (Real.exp_nonneg _)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) smoothingConstant1_pos.le)
      (Real.rpow_nonneg T.property _))
      (mul_nonneg (mul_nonneg (by norm_num) smoothingConstant3_pos.le) (Real.rpow_nonneg T.property _)))

theorem continuous_h2EndpointTimeBound (η : ℝ) : Continuous (h2EndpointTimeBound η) :=
  (continuous_const.mul NNReal.continuous_coe).rexp.mul
    ((continuous_const.mul (NNReal.continuous_coe.rpow_const (fun _ => Or.inr (by norm_num)))).add
      (continuous_const.mul (NNReal.continuous_coe.rpow_const (fun _ => Or.inr (by norm_num)))))

theorem tendsto_h2EndpointTimeBound_zero (η : ℝ) :
    Tendsto (h2EndpointTimeBound η) (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
  simpa only [h2EndpointTimeBound_zero] using (continuous_h2EndpointTimeBound η).tendsto 0

def h2WeightedEndpointKernel (η t r : ℝ) : ℝ :=
  Real.exp (η * (t - r)) * Real.exp ((1 / 2 - η) * r) * h2EndpointSingularKernel r

theorem intervalIntegrable_h2WeightedEndpointKernel (η t a b : ℝ) :
    IntervalIntegrable (h2WeightedEndpointKernel η t) volume a b := by
  exact (intervalIntegrable_h2EndpointSingularKernel a b).continuousOn_mul
    (((continuous_const.mul (continuous_const.sub continuous_id)).rexp.mul
      (continuous_const.mul continuous_id).rexp).continuousOn)

theorem h2WeightedEndpointKernel_le (η : ℝ) (T : ℝ≥0) (t r : ℝ)
    (hr : 0 ≤ r) (hrt : r ≤ t) (htT : t ≤ (T : ℝ)) :
    h2WeightedEndpointKernel η t r ≤
      Real.exp (duhamelExponent η * (T : ℝ)) * h2EndpointSingularKernel r :=
  mul_le_mul_of_nonneg_right (weighted_endpoint_exp_le η T t r hr hrt htT)
    (h2EndpointSingularKernel_nonneg r hr)

theorem integral_h2WeightedEndpointKernel_le (η : ℝ) (T t : ℝ≥0) (htT : t ≤ T) :
    (∫ r : ℝ in 0..(t : ℝ), h2WeightedEndpointKernel η t r) ≤ h2EndpointTimeBound η T := by
  have h := intervalIntegral.integral_mono_on t.property
    (intervalIntegrable_h2WeightedEndpointKernel η t 0 t)
    ((intervalIntegrable_h2EndpointSingularKernel 0 t).const_mul
      (Real.exp (duhamelExponent η * (T : ℝ))))
    (fun r hr => h2WeightedEndpointKernel_le η T t r hr.1 hr.2 htT)
  erw [intervalIntegral.integral_const_mul, integral_h2EndpointSingularKernel] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.property (show (t : ℝ) ≤ (T : ℝ) from htT)
        (by norm_num : (0 : ℝ) ≤ 5 / 8)) (mul_nonneg (by norm_num) smoothingConstant1_pos.le))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.property (show (t : ℝ) ≤ (T : ℝ) from htT)
        (by norm_num : (0 : ℝ) ≤ 1 / 8)) (mul_nonneg (by norm_num) smoothingConstant3_pos.le)))
    (Real.exp_nonneg _)

theorem norm_weighted_endpoint1H2_apply_le (η : ℝ) (T : ℝ≥0) (t : ℝ) (r : ℝ≥0)
    (hr : 0 < r) (hrt : (r : ℝ) ≤ t) (htT : t ≤ (T : ℝ)) (f : L1) :
    ‖Real.exp (η * (t - (r : ℝ))) • endpoint1H2 η r hr f‖ ≤
      Real.exp (duhamelExponent η * (T : ℝ)) * h2EndpointSingularKernel r * ‖f‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), BesselPotentialSpace.norm_toLp_eq]
  have h := mul_le_mul_of_nonneg_left (norm_endpoint1H2_apply_le η r hr f)
    (Real.exp_nonneg (η * (t - (r : ℝ))))
  apply h.trans
  simpa only [h2WeightedEndpointKernel, h2EndpointSingularKernel, mul_assoc] using
    mul_le_mul_of_nonneg_right (h2WeightedEndpointKernel_le η T t r r.property hrt htT) (norm_nonneg f)

end KS
