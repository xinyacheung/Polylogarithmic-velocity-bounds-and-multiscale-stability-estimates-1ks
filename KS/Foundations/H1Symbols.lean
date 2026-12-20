module

public import KS.Foundations.H2Symbols
import Mathlib.Tactic.NormNum

/-! # The negative Bessel weight and the physical first derivative symbol for H¹ -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace KS

def h1Rho (ω : ℝ) : ℂ :=
  (((1 + ω ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

def h1Q1 (ω : ℝ) : ℂ :=
  (physicalFrequencyScale : ℂ) * Complex.I * (ω : ℂ) * h1Rho ω

theorem hasTemperateGrowth_h1Rho : h1Rho.HasTemperateGrowth := by
  simpa only [h1Rho, Function.comp_def, Real.norm_eq_abs, sq_abs] using!
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-(1 / 2 : ℝ)))

theorem hasTemperateGrowth_h1Q1 : h1Q1.HasTemperateGrowth := by
  simpa only [h1Q1, Pi.mul_apply] using!
    (((Function.HasTemperateGrowth.const (physicalFrequencyScale : ℂ)).mul
      (Function.HasTemperateGrowth.const Complex.I)).mul Complex.hasTemperateGrowth_ofReal).mul
      hasTemperateGrowth_h1Rho

theorem continuous_h1Rho : Continuous h1Rho := hasTemperateGrowth_h1Rho.1.continuous

theorem continuous_h1Q1 : Continuous h1Q1 := hasTemperateGrowth_h1Q1.1.continuous

theorem h1Rho_real_nonneg (ω : ℝ) : 0 ≤ (1 + ω ^ 2) ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_nonneg (h2Denominator_pos ω).le _

theorem norm_h1Rho (ω : ℝ) : ‖h1Rho ω‖ = (1 + ω ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [h1Rho, Complex.norm_real, Real.norm_of_nonneg (h1Rho_real_nonneg ω)]

theorem norm_h1Rho_le (ω : ℝ) : ‖h1Rho ω‖ ≤ 1 := by
  rw [norm_h1Rho]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg ω)) (by norm_num)

theorem norm_h1Q1 (ω : ℝ) :
    ‖h1Q1 ω‖ = physicalFrequencyScale * |ω| * (1 + ω ^ 2) ^ (-(1 / 2 : ℝ)) := by
  simp only [h1Q1, norm_mul, Complex.norm_real, Real.norm_of_nonneg physicalFrequencyScale_pos.le,
    Complex.norm_I, mul_one, Real.norm_eq_abs, norm_h1Rho]

theorem norm_h1Q1_le (ω : ℝ) : ‖h1Q1 ω‖ ≤ physicalFrequencyScale := by
  have hsq : ((1 + ω ^ 2) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = (1 + ω ^ 2)⁻¹ := by
    rw [← Real.rpow_mul_natCast (h2Denominator_pos ω).le (-(1 / 2 : ℝ)) 2]
    norm_num [Real.rpow_neg_one]
  have hprodSq : (|ω| * (1 + ω ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [mul_pow, sq_abs, hsq, ← div_eq_mul_inv, one_pow, div_le_iff₀ (h2Denominator_pos ω), one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have hprod : |ω| * (1 + ω ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (h1Rho_real_nonneg ω)) zero_le_one).mp hprodSq
  rw [norm_h1Q1, mul_assoc]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod physicalFrequencyScale_pos.le

theorem h1Rho_memLp_top : MemLp h1Rho ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound continuous_h1Rho.aestronglyMeasurable 1
    (Eventually.of_forall norm_h1Rho_le)

theorem h1Q1_memLp_top : MemLp h1Q1 ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound continuous_h1Q1.aestronglyMeasurable physicalFrequencyScale
    (Eventually.of_forall norm_h1Q1_le)

theorem h1Q1_eq_physicalDerivative (ω : ℝ) :
    h1Q1 ω = (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * h1Rho ω := by
  simp only [h1Q1, physicalFrequencyScale, Complex.ofReal_mul, Complex.ofReal_ofNat]

end KS
