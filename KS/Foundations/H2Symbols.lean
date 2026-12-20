module

public import KS.Fourier.BoundedMultiplier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The concrete negative Bessel and physical derivative symbols for H² -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal

namespace KS

def physicalFrequencyScale : ℝ := 2 * Real.pi

theorem physicalFrequencyScale_pos : 0 < physicalFrequencyScale :=
  mul_pos two_pos Real.pi_pos

theorem one_le_physicalFrequencyScale : 1 ≤ physicalFrequencyScale :=
  show (1 : ℝ) ≤ 2 * Real.pi from by nlinarith [Real.one_le_pi_div_two]

def h2Rho (ω : ℝ) : ℂ := ((1 + ω ^ 2)⁻¹ : ℝ)

def h2Q1 (ω : ℝ) : ℂ :=
  (physicalFrequencyScale : ℂ) * Complex.I * (ω : ℂ) * h2Rho ω

def h2Q2 (ω : ℝ) : ℂ :=
  -((physicalFrequencyScale : ℂ) ^ 2 * (ω : ℂ) ^ 2) * h2Rho ω

theorem hasTemperateGrowth_h2Rho : h2Rho.HasTemperateGrowth := by
  simpa only [h2Rho, Function.comp_def, Real.rpow_neg_one, Real.norm_eq_abs, sq_abs] using!
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1))

theorem hasTemperateGrowth_h2Q1 : h2Q1.HasTemperateGrowth := by
  simpa only [h2Q1, Pi.mul_apply] using!
    (((Function.HasTemperateGrowth.const (physicalFrequencyScale : ℂ)).mul
      (Function.HasTemperateGrowth.const Complex.I)).mul Complex.hasTemperateGrowth_ofReal).mul
      hasTemperateGrowth_h2Rho

theorem hasTemperateGrowth_h2Q2 : h2Q2.HasTemperateGrowth := by
  simpa only [h2Q2, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply] using!
    (((Function.HasTemperateGrowth.const (physicalFrequencyScale : ℂ)).pow 2).mul
      (Complex.hasTemperateGrowth_ofReal.pow 2)).neg.mul hasTemperateGrowth_h2Rho

theorem h2Denominator_pos (ω : ℝ) : 0 < 1 + ω ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ω)

theorem norm_h2Rho (ω : ℝ) : ‖h2Rho ω‖ = (1 + ω ^ 2)⁻¹ := by
  rw [h2Rho, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (h2Denominator_pos ω).le)]

theorem norm_h2Rho_le (ω : ℝ) : ‖h2Rho ω‖ ≤ 1 := by
  rw [norm_h2Rho]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg ω))

theorem norm_h2Q1 (ω : ℝ) :
    ‖h2Q1 ω‖ = physicalFrequencyScale * |ω| / (1 + ω ^ 2) := by
  simp only [h2Q1, norm_mul, Complex.norm_real, Real.norm_of_nonneg physicalFrequencyScale_pos.le,
    Complex.norm_I, mul_one, Real.norm_eq_abs, norm_h2Rho, div_eq_mul_inv]

theorem norm_h2Q2 (ω : ℝ) :
    ‖h2Q2 ω‖ = physicalFrequencyScale ^ 2 * ω ^ 2 / (1 + ω ^ 2) := by
  simp only [h2Q2, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg physicalFrequencyScale_pos.le, Real.norm_eq_abs, sq_abs,
    norm_h2Rho, div_eq_mul_inv]

theorem norm_h2Q1_le (ω : ℝ) : ‖h2Q1 ω‖ ≤ physicalFrequencyScale := by
  rw [norm_h2Q1, div_le_iff₀ (h2Denominator_pos ω)]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_abs ω, sq_nonneg (|ω| - (1 / 2 : ℝ))]) physicalFrequencyScale_pos.le

theorem norm_h2Q2_le (ω : ℝ) : ‖h2Q2 ω‖ ≤ physicalFrequencyScale ^ 2 := by
  rw [norm_h2Q2, div_le_iff₀ (h2Denominator_pos ω)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (sq_nonneg physicalFrequencyScale)

theorem continuous_h2Rho : Continuous h2Rho := hasTemperateGrowth_h2Rho.1.continuous

theorem continuous_h2Q1 : Continuous h2Q1 := hasTemperateGrowth_h2Q1.1.continuous

theorem continuous_h2Q2 : Continuous h2Q2 := hasTemperateGrowth_h2Q2.1.continuous

theorem h2Rho_memLp_top : MemLp h2Rho ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound continuous_h2Rho.aestronglyMeasurable 1
    (Eventually.of_forall norm_h2Rho_le)

theorem h2Q1_memLp_top : MemLp h2Q1 ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound continuous_h2Q1.aestronglyMeasurable physicalFrequencyScale
    (Eventually.of_forall norm_h2Q1_le)

theorem h2Q2_memLp_top : MemLp h2Q2 ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound continuous_h2Q2.aestronglyMeasurable (physicalFrequencyScale ^ 2)
    (Eventually.of_forall norm_h2Q2_le)

end KS
