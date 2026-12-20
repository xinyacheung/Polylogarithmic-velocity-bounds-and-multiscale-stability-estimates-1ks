module

public import KS.Fourier.QuarticBounds
public import KS.Foundations.H2Symbols
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Higher smoothing multipliers from actual half-time frequency multiplication -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal

namespace KS

theorem quartic_second_factor_le (t ξ : ℝ) (ht : 0 < t) :
    ξ ^ 2 * Real.exp (-t * ξ ^ 4 / 4) ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
  have h : (t * ξ ^ 4 / 2) * Real.exp (-(t * ξ ^ 4 / 2)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (by norm_num)
  have hexp : Real.exp (-t * ξ ^ 4 / 4) ^ 2 = Real.exp (-(t * ξ ^ 4 / 2)) := by
    rw [← Real.exp_nat_mul]
    exact congrArg Real.exp (by norm_num; ring)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hr : (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := by
    norm_num [← Real.rpow_mul_natCast ht.le, Real.rpow_neg_one]
  rw [mul_pow, mul_pow, hexp, hr, ← div_eq_mul_inv, le_div_iff₀ ht]
  nlinarith [show (ξ ^ 2) ^ 2 = ξ ^ 4 by ring]

def secondHalfMultiplier (η : ℝ) (t : ℝ≥0) (ω : ℝ) : ℂ :=
  -(((physicalFrequencyScale * ω) ^ 2 : ℝ) : ℂ) * frequencyMultiplier η (t / 2) ω

theorem continuous_secondHalfMultiplier (η : ℝ) (t : ℝ≥0) :
    Continuous (secondHalfMultiplier η t) :=
  (((Complex.ofRealCLM.continuous.comp ((continuous_const.mul continuous_id).pow 2)).neg).mul
    (continuous_frequencyMultiplier η (t / 2)))

theorem norm_secondHalfMultiplier (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    ‖secondHalfMultiplier η t ω‖ =
      (physicalFrequencyScale * ω) ^ 2 * ‖frequencyMultiplier η (t / 2) ω‖ := by
  simp only [secondHalfMultiplier, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

theorem norm_secondHalfMultiplier_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (ω : ℝ) :
    ‖secondHalfMultiplier η t ω‖ ≤
      2 * Real.exp ((1 / 2 - η) * ((t : ℝ) / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [norm_secondHalfMultiplier]
  have hm := mul_le_mul_of_nonneg_left
    (norm_frequencyMultiplier_le_quartic η (t / 2) ω) (sq_nonneg (physicalFrequencyScale * ω))
  have hb := mul_le_mul_of_nonneg_left
    (quartic_second_factor_le (t : ℝ) (physicalFrequencyScale * ω) ht)
    (Real.exp_nonneg ((1 / 2 - η) * ((t : ℝ) / 2)))
  norm_num [physicalFrequencyScale, neg_div, div_mul_eq_mul_div, div_div] at hm hb ⊢
  exact hm.trans (by simpa only [mul_left_comm, mul_assoc, mul_comm] using hb)

theorem secondHalfMultiplier_memLp_top (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    MemLp (secondHalfMultiplier η t) ∞ volume :=
  memLp_top_of_bound (continuous_secondHalfMultiplier η t).aestronglyMeasurable
    (2 * Real.exp ((1 / 2 - η) * ((t : ℝ) / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ)))
    (Eventually.of_forall (norm_secondHalfMultiplier_le η t ht))

def secondFrequencyMultiplier (η : ℝ) (t : ℝ≥0) (ω : ℝ) : ℂ :=
  ((((physicalFrequencyScale * ω : ℝ) : ℂ) * Complex.I) ^ 2) * frequencyMultiplier η t ω

def thirdFrequencyMultiplier (η : ℝ) (t : ℝ≥0) (ω : ℝ) : ℂ :=
  ((((physicalFrequencyScale * ω : ℝ) : ℂ) * Complex.I) ^ 3) * frequencyMultiplier η t ω

theorem secondFrequencyMultiplier_eq_half (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    secondFrequencyMultiplier η t ω = secondHalfMultiplier η t ω * frequencyMultiplier η (t / 2) ω := by
  simp only [secondFrequencyMultiplier, secondHalfMultiplier, mul_pow, Complex.I_sq,
    mul_neg_one, ← Complex.ofReal_pow]
  rw [mul_assoc, ← frequencyMultiplier_add, add_halves]

theorem secondFrequencyMultiplier_eq_derivative (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    secondFrequencyMultiplier η t ω =
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * derivativeFrequencyMultiplier η t ω := by
  simp only [secondFrequencyMultiplier, derivativeFrequencyMultiplier, physicalFrequencyScale,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem thirdFrequencyMultiplier_eq_derivative (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    thirdFrequencyMultiplier η t ω =
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * secondFrequencyMultiplier η t ω := by
  simp only [thirdFrequencyMultiplier, secondFrequencyMultiplier, physicalFrequencyScale,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem thirdFrequencyMultiplier_eq_half (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    thirdFrequencyMultiplier η t ω =
      secondHalfMultiplier η t ω * derivativeFrequencyMultiplier η (t / 2) ω := by
  simp only [thirdFrequencyMultiplier_eq_derivative, secondFrequencyMultiplier_eq_half,
    derivativeFrequencyMultiplier, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_assoc, mul_left_comm, mul_comm]

theorem continuous_secondFrequencyMultiplier (η : ℝ) (t : ℝ≥0) :
    Continuous (secondFrequencyMultiplier η t) :=
  (((Complex.ofRealCLM.continuous.comp (continuous_const.mul continuous_id)).mul
    continuous_const).pow 2).mul (continuous_frequencyMultiplier η t)

theorem continuous_thirdFrequencyMultiplier (η : ℝ) (t : ℝ≥0) :
    Continuous (thirdFrequencyMultiplier η t) :=
  (((Complex.ofRealCLM.continuous.comp (continuous_const.mul continuous_id)).mul
    continuous_const).pow 3).mul (continuous_frequencyMultiplier η t)

theorem continuous_secondFrequencyMultiplier_time (η ω : ℝ) :
    Continuous (fun t : ℝ≥0 => secondFrequencyMultiplier η t ω) :=
  (continuous_frequencyMultiplier_time η ω).const_mul _

theorem continuous_thirdFrequencyMultiplier_time (η ω : ℝ) :
    Continuous (fun t : ℝ≥0 => thirdFrequencyMultiplier η t ω) :=
  (continuous_frequencyMultiplier_time η ω).const_mul _

def smoothingMultiplier2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 :=
  boundedL2Multiplier (secondHalfMultiplier η t) (secondHalfMultiplier_memLp_top η t ht)
    (smoothingMultiplier0 η (t / 2) (half_pos ht))

def smoothingMultiplier3 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 :=
  boundedL2Multiplier (secondHalfMultiplier η t) (secondHalfMultiplier_memLp_top η t ht)
    (smoothingMultiplier1 η (t / 2) (half_pos ht))

theorem coeFn_smoothingMultiplier2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    smoothingMultiplier2 η t ht =ᵐ[volume] secondFrequencyMultiplier η t := by
  filter_upwards [coeFn_boundedL2Multiplier (secondHalfMultiplier η t)
    (secondHalfMultiplier_memLp_top η t ht) (smoothingMultiplier0 η (t / 2) (half_pos ht)),
    coeFn_smoothingMultiplier0 η (t / 2) (half_pos ht)] with ω hmul h0
  simp only [smoothingMultiplier2, hmul, h0, secondFrequencyMultiplier_eq_half]

theorem coeFn_smoothingMultiplier3 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    smoothingMultiplier3 η t ht =ᵐ[volume] thirdFrequencyMultiplier η t := by
  filter_upwards [coeFn_boundedL2Multiplier (secondHalfMultiplier η t)
    (secondHalfMultiplier_memLp_top η t ht) (smoothingMultiplier1 η (t / 2) (half_pos ht)),
    coeFn_smoothingMultiplier1 η (t / 2) (half_pos ht)] with ω hmul h1
  simp only [smoothingMultiplier3, hmul, h1, thirdFrequencyMultiplier_eq_half]

theorem secondFrequencyMultiplier_memLp_two (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    MemLp (secondFrequencyMultiplier η t) 2 volume :=
  (memLp_congr_ae (coeFn_smoothingMultiplier2 η t ht)).mp (Lp.memLp (smoothingMultiplier2 η t ht))

theorem thirdFrequencyMultiplier_memLp_two (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    MemLp (thirdFrequencyMultiplier η t) 2 volume :=
  (memLp_congr_ae (coeFn_smoothingMultiplier3 η t ht)).mp (Lp.memLp (smoothingMultiplier3 η t ht))

def smoothingConstant2 : ℝ := 4 * smoothingConstant0

def smoothingConstant3 : ℝ := 4 * smoothingConstant1

theorem smoothingConstant2_pos : 0 < smoothingConstant2 := mul_pos (by norm_num) smoothingConstant0_pos

theorem smoothingConstant3_pos : 0 < smoothingConstant3 := mul_pos (by norm_num) smoothingConstant1_pos

theorem rpow_half_neg_le (t α : ℝ) (ht : 0 < t) (hα : α ≤ 1) :
    (t / 2) ^ (-α) ≤ 2 * t ^ (-α) := by
  rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (x := 2) (by norm_num), div_inv_eq_mul]
  simpa only [Real.rpow_one, mul_comm] using mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα)
    (Real.rpow_nonneg ht.le (-α))

theorem halfTime_smoothing_bound (C γ t α : ℝ) (hC : 0 ≤ C) (ht : 0 < t) (hα : α ≤ 1) :
    (2 * Real.exp (γ * (t / 2)) * t ^ (-(1 / 2 : ℝ))) *
      (C * Real.exp (γ * (t / 2)) * (t / 2) ^ (-α)) ≤
      (4 * C) * Real.exp (γ * t) * t ^ (-(1 / 2 + α)) := by
  have hp := mul_le_mul_of_nonneg_left (rpow_half_neg_le t α ht hα)
    (show 0 ≤ (2 * Real.exp (γ * (t / 2)) * t ^ (-(1 / 2 : ℝ))) *
      (C * Real.exp (γ * (t / 2))) from by positivity)
  have he : Real.exp (γ * (t / 2)) * Real.exp (γ * (t / 2)) = Real.exp (γ * t) :=
    (Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring))
  have hr : t ^ (-(1 / 2 : ℝ)) * t ^ (-α) = t ^ (-(1 / 2 + α)) :=
    (Real.rpow_add ht _ _).symm.trans (congrArg (fun r : ℝ => t ^ r) (by ring))
  rw [← he, ← hr]
  convert! hp using 1 <;> ring

theorem norm_smoothingMultiplier2_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier2 η t ht‖ ≤ smoothingConstant2 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(5 / 8 : ℝ)) := by
  have hmul := norm_boundedL2Multiplier_apply_le (secondHalfMultiplier η t)
    (secondHalfMultiplier_memLp_top η t ht)
    (2 * Real.exp ((1 / 2 - η) * ((t : ℝ) / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ)))
    (norm_secondHalfMultiplier_le η t ht) (smoothingMultiplier0 η (t / 2) (half_pos ht))
  have h0 := mul_le_mul_of_nonneg_left (norm_smoothingMultiplier0_le η (t / 2) (half_pos ht))
    (show 0 ≤ 2 * Real.exp ((1 / 2 - η) * ((t : ℝ) / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ))
      from by positivity)
  apply (hmul.trans h0).trans
  convert! halfTime_smoothing_bound smoothingConstant0 (1 / 2 - η) (t : ℝ) (1 / 8)
    smoothingConstant0_pos.le ht (by norm_num) using 1
  norm_num [smoothingConstant2]

theorem norm_smoothingMultiplier3_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier3 η t ht‖ ≤ smoothingConstant3 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(7 / 8 : ℝ)) := by
  have hmul := norm_boundedL2Multiplier_apply_le (secondHalfMultiplier η t)
    (secondHalfMultiplier_memLp_top η t ht)
    (2 * Real.exp ((1 / 2 - η) * ((t : ℝ) / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ)))
    (norm_secondHalfMultiplier_le η t ht) (smoothingMultiplier1 η (t / 2) (half_pos ht))
  have h1 := mul_le_mul_of_nonneg_left (norm_smoothingMultiplier1_le η (t / 2) (half_pos ht))
    (show 0 ≤ 2 * Real.exp ((1 / 2 - η) * ((t : ℝ) / 2)) * (t : ℝ) ^ (-(1 / 2 : ℝ))
      from by positivity)
  apply (hmul.trans h1).trans
  convert! halfTime_smoothing_bound smoothingConstant1 (1 / 2 - η) (t : ℝ) (3 / 8)
    smoothingConstant1_pos.le ht (by norm_num) using 1
  norm_num [smoothingConstant3]

end KS
