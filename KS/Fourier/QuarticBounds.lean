module

public import KS.Fourier.L1Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartic integrals and the actual L² smoothing multipliers

The reference integrals are finite by Gaussian comparison. Their time scaling
uses the actual real-line Lebesgue change of variables, including the 2π factor.
These estimates prove L² membership and quantitative bounds for the production
multiplier and its first spatial-derivative frequency factor at positive times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace KS

def quarticProfile0 (y : ℝ) : ℝ := Real.exp (-y ^ 4)

def quarticProfile1 (y : ℝ) : ℝ := y ^ 2 * quarticProfile0 y

theorem quarticProfile0_le_gaussian (y : ℝ) :
    quarticProfile0 y ≤ Real.exp (1 / 4) * Real.exp (-y ^ 2) := by
  rw [quarticProfile0, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (y ^ 2 - 1 / 2)]

theorem quarticProfile0_nonneg (y : ℝ) : 0 ≤ quarticProfile0 y := Real.exp_nonneg _

theorem quarticProfile1_nonneg (y : ℝ) : 0 ≤ quarticProfile1 y :=
  mul_nonneg (sq_nonneg y) (quarticProfile0_nonneg y)

theorem continuous_quarticProfile0 : Continuous quarticProfile0 :=
  (continuous_id.pow 4).neg.rexp

theorem continuous_quarticProfile1 : Continuous quarticProfile1 :=
  (continuous_id.pow 2).mul continuous_quarticProfile0

theorem integrable_quarticProfile0 : Integrable quarticProfile0 volume := by
  refine ((integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp (1 / 4))).mono'
    continuous_quarticProfile0.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun y => by
    simpa only [Real.norm_of_nonneg (quarticProfile0_nonneg y), neg_mul, one_mul] using
      quarticProfile0_le_gaussian y)

theorem integrable_quarticProfile1 : Integrable quarticProfile1 volume := by
  have h : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-y ^ 2)) volume := by
    simpa only [Real.rpow_two, neg_mul, one_mul] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (s := 2) (by norm_num)
  refine (h.const_mul (Real.exp (1 / 4))).mono' continuous_quarticProfile1.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun y => by
    simpa only [quarticProfile1,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg y) (quarticProfile0_nonneg y)), mul_left_comm] using
      mul_le_mul_of_nonneg_left (quarticProfile0_le_gaussian y) (sq_nonneg y))

def quarticIntegral0 : ℝ := ∫ y : ℝ, quarticProfile0 y

def quarticIntegral1 : ℝ := ∫ y : ℝ, quarticProfile1 y

theorem quarticIntegral0_nonneg : 0 ≤ quarticIntegral0 := integral_nonneg quarticProfile0_nonneg

theorem quarticIntegral1_nonneg : 0 ≤ quarticIntegral1 := integral_nonneg quarticProfile1_nonneg

def smoothingConstant0 : ℝ := 1 + Real.sqrt (quarticIntegral0 / (2 * Real.pi))

def smoothingConstant1 : ℝ := 1 + Real.sqrt (quarticIntegral1 / (2 * Real.pi))

theorem smoothingConstant0_pos : 0 < smoothingConstant0 :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)

theorem smoothingConstant1_pos : 0 < smoothingConstant1 :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)

def quarticScale (t : ℝ≥0) : ℝ := (t : ℝ) ^ (1 / 4 : ℝ)

theorem quarticScale_pos (t : ℝ≥0) (ht : 0 < t) : 0 < quarticScale t :=
  Real.rpow_pos_of_pos (show 0 < (t : ℝ) from ht) _

theorem quarticScale_pow_four (t : ℝ≥0) : quarticScale t ^ 4 = (t : ℝ) := by
  simpa [quarticScale] using
    Real.rpow_inv_natCast_pow (x := (t : ℝ)) (n := 4) t.property (by decide)

def quarticWeight0 (t : ℝ≥0) (ω : ℝ) : ℝ :=
  Real.exp (-(t : ℝ) * (2 * Real.pi * ω) ^ 4)

def quarticWeight1 (t : ℝ≥0) (ω : ℝ) : ℝ :=
  (2 * Real.pi * ω) ^ 2 * quarticWeight0 t ω

theorem quarticWeight0_nonneg (t : ℝ≥0) (ω : ℝ) : 0 ≤ quarticWeight0 t ω :=
  Real.exp_nonneg _

theorem quarticWeight1_nonneg (t : ℝ≥0) (ω : ℝ) : 0 ≤ quarticWeight1 t ω :=
  mul_nonneg (sq_nonneg _) (quarticWeight0_nonneg t ω)

theorem quarticWeight0_eq_profile (t : ℝ≥0) (ω : ℝ) :
    quarticWeight0 t ω = quarticProfile0 ((quarticScale t * (2 * Real.pi)) * ω) := by
  simp only [quarticWeight0, quarticProfile0, mul_pow, quarticScale_pow_four, mul_assoc, neg_mul]

theorem quarticWeight1_eq_profile (t : ℝ≥0) (ht : 0 < t) (ω : ℝ) :
    quarticWeight1 t ω = (quarticScale t ^ 2)⁻¹ *
      quarticProfile1 ((quarticScale t * (2 * Real.pi)) * ω) := by
  simp only [quarticWeight1, quarticProfile1, quarticWeight0_eq_profile, mul_pow,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (quarticScale_pos t ht))), one_mul]

theorem quarticFrequencyScale_pos (t : ℝ≥0) (ht : 0 < t) :
    0 < quarticScale t * (2 * Real.pi) :=
  mul_pos (quarticScale_pos t ht) (mul_pos zero_lt_two Real.pi_pos)

theorem integrable_quarticWeight0 (t : ℝ≥0) (ht : 0 < t) :
    Integrable (quarticWeight0 t) volume :=
  (integrable_quarticProfile0.comp_mul_left' (ne_of_gt (quarticFrequencyScale_pos t ht))).congr
    (Eventually.of_forall (fun ω => (quarticWeight0_eq_profile t ω).symm))

theorem integrable_quarticWeight1 (t : ℝ≥0) (ht : 0 < t) :
    Integrable (quarticWeight1 t) volume :=
  ((integrable_quarticProfile1.comp_mul_left' (ne_of_gt (quarticFrequencyScale_pos t ht))).const_mul
    (quarticScale t ^ 2)⁻¹).congr
      (Eventually.of_forall (fun ω => (quarticWeight1_eq_profile t ht ω).symm))

theorem integral_quarticWeight0 (t : ℝ≥0) (ht : 0 < t) :
    (∫ ω : ℝ, quarticWeight0 t ω) =
      (quarticIntegral0 / (2 * Real.pi)) * (t : ℝ) ^ (-(1 / 4 : ℝ)) := by
  simp_rw [quarticWeight0_eq_profile]
  rw [Measure.integral_comp_mul_left]
  rw [abs_of_pos (inv_pos.mpr (quarticFrequencyScale_pos t ht)), smul_eq_mul]
  simp only [quarticScale, mul_inv, quarticIntegral0, Real.rpow_neg (x := (t : ℝ)) t.property,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem quarticScale_pow_three (t : ℝ≥0) : quarticScale t ^ 3 = (t : ℝ) ^ (3 / 4 : ℝ) := by
  norm_num [quarticScale, ← Real.rpow_mul_natCast (x := (t : ℝ)) t.property]

theorem integral_quarticWeight1 (t : ℝ≥0) (ht : 0 < t) :
    (∫ ω : ℝ, quarticWeight1 t ω) =
      (quarticIntegral1 / (2 * Real.pi)) * (t : ℝ) ^ (-(3 / 4 : ℝ)) := by
  simp_rw [quarticWeight1_eq_profile t ht]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr (quarticFrequencyScale_pos t ht)), smul_eq_mul]
  rw [Real.rpow_neg (x := (t : ℝ)) t.property, ← quarticScale_pow_three t]
  simp only [mul_inv, ← inv_pow, quarticIntegral1, div_eq_mul_inv]
  ring

theorem norm_frequencyMultiplier_le_quartic (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    ‖frequencyMultiplier η t ω‖ ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) *
      Real.exp (-(t : ℝ) * (2 * Real.pi * ω) ^ 4 / 2) := by
  simpa only [frequencyMultiplier, linearMultiplier, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), neg_sub, NNReal.toReal] using
    linearMultiplier_coercive_le η (2 * Real.pi * ω) t.property

theorem norm_frequencyMultiplier_sq_le_quartic (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    ‖frequencyMultiplier η t ω‖ ^ 2 ≤
      Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 * quarticWeight0 t ω := by
  have hsq : ‖frequencyMultiplier η t ω‖ ^ 2 ≤
      (Real.exp ((1 / 2 - η) * (t : ℝ)) *
        Real.exp (-(t : ℝ) * (2 * Real.pi * ω) ^ 4 / 2)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_frequencyMultiplier_le_quartic η t ω)
  simpa only [mul_pow, Real.exp_half, Real.sq_sqrt, Real.exp_nonneg, quarticWeight0] using hsq

theorem integrable_sq_norm_frequencyMultiplier (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    Integrable (fun ω : ℝ => ‖frequencyMultiplier η t ω‖ ^ 2) volume := by
  refine ((integrable_quarticWeight0 t ht).const_mul
    (Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2)).mono'
      ((continuous_frequencyMultiplier η t).norm.pow 2).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun ω => by
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖frequencyMultiplier η t ω‖)] using
      norm_frequencyMultiplier_sq_le_quartic η t ω)

theorem frequencyMultiplier_memLp_two (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    MemLp (frequencyMultiplier η t) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (continuous_frequencyMultiplier η t).aestronglyMeasurable).mpr
    (integrable_sq_norm_frequencyMultiplier η t ht)

def smoothingMultiplier0 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 :=
  (frequencyMultiplier_memLp_two η t ht).toLp (frequencyMultiplier η t)

theorem coeFn_smoothingMultiplier0 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    smoothingMultiplier0 η t ht =ᵐ[volume] frequencyMultiplier η t :=
  (frequencyMultiplier_memLp_two η t ht).coeFn_toLp

def derivativeFrequencyMultiplier (η : ℝ) (t : ℝ≥0) (ω : ℝ) : ℂ :=
  ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I * frequencyMultiplier η t ω

theorem continuous_derivativeFrequencyMultiplier (η : ℝ) (t : ℝ≥0) :
    Continuous (derivativeFrequencyMultiplier η t) :=
  ((Complex.ofRealCLM.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
    (continuous_frequencyMultiplier η t)

theorem norm_derivativeFrequencyMultiplier_sq (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    ‖derivativeFrequencyMultiplier η t ω‖ ^ 2 =
      (2 * Real.pi * ω) ^ 2 * ‖frequencyMultiplier η t ω‖ ^ 2 := by
  simp only [derivativeFrequencyMultiplier, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, mul_pow, Real.norm_eq_abs, sq_abs]

theorem norm_derivativeFrequencyMultiplier_sq_le_quartic (η : ℝ) (t : ℝ≥0) (ω : ℝ) :
    ‖derivativeFrequencyMultiplier η t ω‖ ^ 2 ≤
      Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 * quarticWeight1 t ω := by
  rw [norm_derivativeFrequencyMultiplier_sq]
  simpa only [quarticWeight1, mul_left_comm] using
    mul_le_mul_of_nonneg_left (norm_frequencyMultiplier_sq_le_quartic η t ω)
      (sq_nonneg (2 * Real.pi * ω))

theorem integrable_sq_norm_derivativeFrequencyMultiplier (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    Integrable (fun ω : ℝ => ‖derivativeFrequencyMultiplier η t ω‖ ^ 2) volume := by
  refine ((integrable_quarticWeight1 t ht).const_mul
    (Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2)).mono'
      ((continuous_derivativeFrequencyMultiplier η t).norm.pow 2).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun ω => by
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖derivativeFrequencyMultiplier η t ω‖)] using
      norm_derivativeFrequencyMultiplier_sq_le_quartic η t ω)

theorem derivativeFrequencyMultiplier_memLp_two (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    MemLp (derivativeFrequencyMultiplier η t) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (continuous_derivativeFrequencyMultiplier η t).aestronglyMeasurable).mpr
      (integrable_sq_norm_derivativeFrequencyMultiplier η t ht)

def smoothingMultiplier1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 :=
  (derivativeFrequencyMultiplier_memLp_two η t ht).toLp (derivativeFrequencyMultiplier η t)

theorem coeFn_smoothingMultiplier1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    smoothingMultiplier1 η t ht =ᵐ[volume] derivativeFrequencyMultiplier η t :=
  (derivativeFrequencyMultiplier_memLp_two η t ht).coeFn_toLp

theorem norm_smoothingMultiplier0_sq (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier0 η t ht‖ ^ 2 = ∫ ω : ℝ, ‖frequencyMultiplier η t ω‖ ^ 2 :=
  (l2_norm_sq_eq_integral _).trans (integral_congr_ae
    ((coeFn_smoothingMultiplier0 η t ht).mono
      (fun _ hω => congrArg (fun z : ℂ => ‖z‖ ^ 2) hω)))

theorem norm_smoothingMultiplier1_sq (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier1 η t ht‖ ^ 2 = ∫ ω : ℝ, ‖derivativeFrequencyMultiplier η t ω‖ ^ 2 :=
  (l2_norm_sq_eq_integral _).trans (integral_congr_ae
    ((coeFn_smoothingMultiplier1 η t ht).mono
      (fun _ hω => congrArg (fun z : ℂ => ‖z‖ ^ 2) hω)))

theorem norm_smoothingMultiplier0_sq_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier0 η t ht‖ ^ 2 ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 *
      (quarticIntegral0 / (2 * Real.pi)) * (t : ℝ) ^ (-(1 / 4 : ℝ)) := by
  simpa only [← norm_smoothingMultiplier0_sq η t ht, integral_const_mul,
    integral_quarticWeight0 t ht, mul_assoc] using
    integral_mono_ae (integrable_sq_norm_frequencyMultiplier η t ht)
      ((integrable_quarticWeight0 t ht).const_mul (Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2))
      (Eventually.of_forall (norm_frequencyMultiplier_sq_le_quartic η t))

theorem norm_smoothingMultiplier1_sq_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier1 η t ht‖ ^ 2 ≤ Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2 *
      (quarticIntegral1 / (2 * Real.pi)) * (t : ℝ) ^ (-(3 / 4 : ℝ)) := by
  simpa only [← norm_smoothingMultiplier1_sq η t ht, integral_const_mul,
    integral_quarticWeight1 t ht, mul_assoc] using
    integral_mono_ae (integrable_sq_norm_derivativeFrequencyMultiplier η t ht)
      ((integrable_quarticWeight1 t ht).const_mul (Real.exp ((1 / 2 - η) * (t : ℝ)) ^ 2))
      (Eventually.of_forall (norm_derivativeFrequencyMultiplier_sq_le_quartic η t))

theorem rpow_neg_eighth_sq (t : ℝ≥0) :
    ((t : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 = (t : ℝ) ^ (-(1 / 4 : ℝ)) := by
  norm_num [← Real.rpow_mul_natCast (x := (t : ℝ)) t.property]

theorem rpow_neg_three_eighths_sq (t : ℝ≥0) :
    ((t : ℝ) ^ (-(3 / 8 : ℝ))) ^ 2 = (t : ℝ) ^ (-(3 / 4 : ℝ)) := by
  norm_num [← Real.rpow_mul_natCast (x := (t : ℝ)) t.property]

theorem norm_smoothingMultiplier0_le_base (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier0 η t ht‖ ≤ Real.sqrt (quarticIntegral0 / (2 * Real.pi)) *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 8 : ℝ)) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg quarticIntegral0_nonneg (mul_pos zero_lt_two Real.pi_pos).le),
    rpow_neg_eighth_sq]
  simpa only [mul_comm] using norm_smoothingMultiplier0_sq_le η t ht

theorem norm_smoothingMultiplier1_le_base (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier1 η t ht‖ ≤ Real.sqrt (quarticIntegral1 / (2 * Real.pi)) *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 8 : ℝ)) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg quarticIntegral1_nonneg (mul_pos zero_lt_two Real.pi_pos).le),
    rpow_neg_three_eighths_sq]
  simpa only [mul_comm] using norm_smoothingMultiplier1_sq_le η t ht

theorem norm_smoothingMultiplier0_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier0 η t ht‖ ≤ smoothingConstant0 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(1 / 8 : ℝ)) :=
  (norm_smoothingMultiplier0_le_base η t ht).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (show Real.sqrt (quarticIntegral0 / (2 * Real.pi)) ≤ smoothingConstant0 from
          le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _))
      (Real.rpow_nonneg (x := (t : ℝ)) t.property _))

theorem norm_smoothingMultiplier1_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ‖smoothingMultiplier1 η t ht‖ ≤ smoothingConstant1 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 8 : ℝ)) :=
  (norm_smoothingMultiplier1_le_base η t ht).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (show Real.sqrt (quarticIntegral1 / (2 * Real.pi)) ≤ smoothingConstant1 from
          le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _))
      (Real.rpow_nonneg (x := (t : ℝ)) t.property _))

end KS
