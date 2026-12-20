module

public import KS.Foundations.H3Embedding
public import KS.Foundations.H2AngularNorm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The physical Fourier-weighted H³ norm and its angular-frequency integral -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal

namespace KS

def h3StandardIntegrand (V : H3) (ω : ℝ) : ℝ :=
  (1 + ω ^ 2) ^ 3 * ‖fourierL2 (h3ToL2 V) ω‖ ^ 2

def h3PhysicalIntegrand (V : H3) (ω : ℝ) : ℝ :=
  (1 + physicalFrequencyScale ^ 2 * ω ^ 2) ^ 3 * ‖fourierL2 (h3ToL2 V) ω‖ ^ 2

theorem h3StandardIntegrand_eq_ae (V : H3) :
    h3StandardIntegrand V =ᵐ[volume] fun ω => ‖fourierL2 V.toLp ω‖ ^ 2 := by
  filter_upwards [coeFn_fourierL2_h3ToL2 V] with ω hω
  have hbase := h2Denominator_pos ω
  have hρ : ‖h1Rho ω‖ ^ 2 = (1 + ω ^ 2)⁻¹ := by
    rw [norm_h1Rho, ← Real.rpow_mul_natCast hbase.le (-(1 / 2 : ℝ)) 2]
    norm_num [Real.rpow_neg_one]
  simp only [h3StandardIntegrand, hω, norm_mul, mul_pow, hρ, norm_h2Rho]
  calc
    _ = ((1 + ω ^ 2) ^ 3 * ((1 + ω ^ 2)⁻¹) ^ 3) * ‖fourierL2 V.toLp ω‖ ^ 2 := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hbase.ne', one_pow, one_mul]

theorem integrable_h3StandardIntegrand (V : H3) : Integrable (h3StandardIntegrand V) volume :=
  (Lp.memLp (fourierL2 V.toLp)).norm.integrable_sq.congr (h3StandardIntegrand_eq_ae V).symm

theorem integral_h3StandardIntegrand (V : H3) :
    (∫ ω : ℝ, h3StandardIntegrand V ω) = ‖V‖ ^ 2 := by
  calc
    _ = ∫ ω : ℝ, ‖fourierL2 V.toLp ω‖ ^ 2 := integral_congr_ae (h3StandardIntegrand_eq_ae V)
    _ = ‖fourierL2 V.toLp‖ ^ 2 := (l2_norm_sq_eq_integral (fourierL2 V.toLp)).symm
    _ = _ := by rw [LinearIsometryEquiv.norm_map, BesselPotentialSpace.norm_toLp_eq]

theorem h3PhysicalIntegrand_nonneg (V : H3) (ω : ℝ) : 0 ≤ h3PhysicalIntegrand V ω :=
  mul_nonneg (pow_nonneg (h2PhysicalWeight_pos ω).le _) (sq_nonneg _)

theorem h3StandardIntegrand_le_physical (V : H3) (ω : ℝ) :
    h3StandardIntegrand V ω ≤ h3PhysicalIntegrand V ω :=
  mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (h2Denominator_pos ω).le (h2StandardWeight_le_physical ω) 3) (sq_nonneg _)

theorem h3PhysicalIntegrand_le_standard (V : H3) (ω : ℝ) :
    h3PhysicalIntegrand V ω ≤ physicalFrequencyScale ^ 6 * h3StandardIntegrand V ω := by
  unfold h3PhysicalIntegrand h3StandardIntegrand
  calc
    _ ≤ (physicalFrequencyScale ^ 2 * (1 + ω ^ 2)) ^ 3 * ‖fourierL2 (h3ToL2 V) ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (h2PhysicalWeight_pos ω).le (h2PhysicalWeight_le ω) 3) (sq_nonneg _)
    _ = _ := by ring

theorem integrable_h3PhysicalIntegrand (V : H3) : Integrable (h3PhysicalIntegrand V) volume := by
  have hweight : Continuous (fun ω : ℝ => (1 + physicalFrequencyScale ^ 2 * ω ^ 2) ^ 3) := by
    fun_prop
  have hmeas : AEStronglyMeasurable (h3PhysicalIntegrand V) volume :=
    hweight.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (fourierL2 (h3ToL2 V))).norm.pow 2)
  refine ((integrable_h3StandardIntegrand V).const_mul (physicalFrequencyScale ^ 6)).mono' hmeas ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (h3PhysicalIntegrand_nonneg V ω)]
    exact h3PhysicalIntegrand_le_standard V ω

theorem integral_h3PhysicalIntegrand_nonneg (V : H3) :
    0 ≤ ∫ ω : ℝ, h3PhysicalIntegrand V ω :=
  integral_nonneg (h3PhysicalIntegrand_nonneg V)

theorem norm_sq_le_integral_h3PhysicalIntegrand (V : H3) :
    ‖V‖ ^ 2 ≤ ∫ ω : ℝ, h3PhysicalIntegrand V ω := by
  rw [← integral_h3StandardIntegrand V]
  exact integral_mono (integrable_h3StandardIntegrand V) (integrable_h3PhysicalIntegrand V)
    (h3StandardIntegrand_le_physical V)

theorem integral_h3PhysicalIntegrand_le (V : H3) :
    (∫ ω : ℝ, h3PhysicalIntegrand V ω) ≤ physicalFrequencyScale ^ 6 * ‖V‖ ^ 2 := by
  rw [← integral_h3StandardIntegrand V, ← integral_const_mul]
  exact integral_mono (integrable_h3PhysicalIntegrand V)
    ((integrable_h3StandardIntegrand V).const_mul (physicalFrequencyScale ^ 6))
    (h3PhysicalIntegrand_le_standard V)

def h3N3 (V : H3) : ℝ := Real.sqrt (∫ ω : ℝ, h3PhysicalIntegrand V ω)

theorem h3N3_nonneg (V : H3) : 0 ≤ h3N3 V := Real.sqrt_nonneg _

theorem h3N3_sq_eq_integral (V : H3) : h3N3 V ^ 2 = ∫ ω : ℝ, h3PhysicalIntegrand V ω :=
  Real.sq_sqrt (integral_h3PhysicalIntegrand_nonneg V)

theorem norm_le_h3N3 (V : H3) : ‖V‖ ≤ h3N3 V := by
  apply (sq_le_sq₀ (norm_nonneg V) (h3N3_nonneg V)).mp
  rw [h3N3_sq_eq_integral]
  exact norm_sq_le_integral_h3PhysicalIntegrand V

theorem h3N3_le (V : H3) : h3N3 V ≤ physicalFrequencyScale ^ 3 * ‖V‖ := by
  apply (sq_le_sq₀ (h3N3_nonneg V)
    (mul_nonneg (pow_nonneg physicalFrequencyScale_pos.le _) (norm_nonneg V))).mp
  rw [h3N3_sq_eq_integral]
  exact (integral_h3PhysicalIntegrand_le V).trans_eq (by ring)

theorem h3N3_eq_zero_iff (V : H3) : h3N3 V = 0 ↔ V = 0 := by
  constructor
  · intro h
    exact norm_eq_zero.mp (le_antisymm ((norm_le_h3N3 V).trans_eq h) (norm_nonneg V))
  · rintro rfl
    exact le_antisymm (by simpa only [norm_zero, mul_zero] using h3N3_le (0 : H3)) (h3N3_nonneg 0)

def h3AngularIntegrand (V : H3) (ξ : ℝ) : ℝ :=
  (1 + ξ ^ 2) ^ 3 * ‖angularFourierL2 (h3ToL2 V) ξ‖ ^ 2

theorem h3AngularIntegrand_eq_scaled (V : H3) (ξ : ℝ) :
    h3AngularIntegrand V ξ = physicalFrequencyScale⁻¹ * h3PhysicalIntegrand V (ξ / physicalFrequencyScale) := by
  simp only [h3AngularIntegrand, angularFourierL2, h3PhysicalIntegrand,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg physicalFrequencyScale_pos.le _),
    mul_pow, angularNormalization_sq, angularFrequency_weight]
  ring

theorem integrable_h3AngularIntegrand (V : H3) : Integrable (h3AngularIntegrand V) volume := by
  have h := ((integrable_h3PhysicalIntegrand V).comp_mul_left'
    (inv_ne_zero physicalFrequencyScale_pos.ne')).const_mul physicalFrequencyScale⁻¹
  exact h.congr (Eventually.of_forall fun ξ => by
    simpa only [div_eq_mul_inv, mul_comm] using (h3AngularIntegrand_eq_scaled V ξ).symm)

theorem integral_h3AngularIntegrand (V : H3) :
    (∫ ξ : ℝ, h3AngularIntegrand V ξ) = h3N3 V ^ 2 := by
  simp_rw [h3AngularIntegrand_eq_scaled]
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos physicalFrequencyScale_pos,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ physicalFrequencyScale_pos.ne', one_mul,
    ← h3N3_sq_eq_integral]

end KS
