module

public import KS.Foundations.H2Characterization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact physical H² norm and its Plancherel identities -/

@[expose] public section
noncomputable section
open MeasureTheory Filter SchwartzMap LineDeriv
open scoped ENNReal NNReal

namespace KS

def h2Jphys : H2 →L[ℂ] L2 := h2ToL2 - h2D2

def h2N2 (U : H2) : ℝ := ‖h2Jphys U‖

theorem h2Jphys_apply (U : H2) : h2Jphys U = h2ToL2 U - h2D2 U := rfl

theorem h2N2_nonneg (U : H2) : 0 ≤ h2N2 U := norm_nonneg _

theorem h2N2_liftH2 (f g : L2)
    (h : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) = (g : 𝓢'(ℝ, ℂ))) :
    h2N2 (liftH2 f g h) = ‖f - g‖ := by
  rw [h2N2, h2Jphys_apply, h2ToL2_liftH2, h2D2_liftH2]

theorem coeFn_fourierL2_h2Jphys (U : H2) :
    fourierL2 (h2Jphys U) =ᵐ[volume] fun ω =>
      ((1 + physicalFrequencyScale ^ 2 * ω ^ 2 : ℝ) : ℂ) * fourierL2 (h2ToL2 U) ω := by
  rw [h2Jphys_apply, map_sub]
  filter_upwards [Lp.coeFn_sub (fourierL2 (h2ToL2 U)) (fourierL2 (h2D2 U)),
    coeFn_fourierL2_h2D2 U] with ω hsub h2
  simp only [hsub, Pi.sub_apply, h2, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_pow, add_mul, one_mul, neg_mul, sub_neg_eq_add]

def h2PhysicalIntegrand (U : H2) (ω : ℝ) : ℝ :=
  (1 + physicalFrequencyScale ^ 2 * ω ^ 2) ^ 2 * ‖fourierL2 (h2ToL2 U) ω‖ ^ 2

theorem h2PhysicalWeight_pos (ω : ℝ) : 0 < 1 + physicalFrequencyScale ^ 2 * ω ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem h2PhysicalIntegrand_eq_ae (U : H2) :
    h2PhysicalIntegrand U =ᵐ[volume] fun ω => ‖fourierL2 (h2Jphys U) ω‖ ^ 2 := by
  filter_upwards [coeFn_fourierL2_h2Jphys U] with ω hω
  simp only [h2PhysicalIntegrand, hω, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (h2PhysicalWeight_pos ω).le, mul_pow]

theorem integrable_h2PhysicalIntegrand (U : H2) : Integrable (h2PhysicalIntegrand U) volume :=
  (Lp.memLp (fourierL2 (h2Jphys U))).norm.integrable_sq.congr (h2PhysicalIntegrand_eq_ae U).symm

theorem h2N2_sq_eq_integral (U : H2) : h2N2 U ^ 2 = ∫ ω : ℝ, h2PhysicalIntegrand U ω :=
  (congrArg (fun r : ℝ => r ^ 2) (fourierL2.norm_map (h2Jphys U))).symm.trans
    ((l2_norm_sq_eq_integral (fourierL2 (h2Jphys U))).trans
      (integral_congr_ae (h2PhysicalIntegrand_eq_ae U).symm))

theorem coeFn_fourierL2_h2Coordinate (U : H2) :
    fourierL2 U.toLp =ᵐ[volume] fun ω =>
      ((1 + ω ^ 2 : ℝ) : ℂ) * fourierL2 (h2ToL2 U) ω := by
  filter_upwards [coeFn_fourierL2_h2ToL2 U] with ω hω
  simp only [hω, h2Rho, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (h2Denominator_pos ω).ne', Complex.ofReal_one, one_mul]

theorem h2PhysicalWeight_le (ω : ℝ) :
    1 + physicalFrequencyScale ^ 2 * ω ^ 2 ≤ physicalFrequencyScale ^ 2 * (1 + ω ^ 2) := by
  nlinarith [one_le_physicalFrequencyScale]

theorem h2StandardWeight_le_physical (ω : ℝ) :
    1 + ω ^ 2 ≤ 1 + physicalFrequencyScale ^ 2 * ω ^ 2 := by
  nlinarith [one_le_physicalFrequencyScale, sq_nonneg ω,
    mul_nonneg (sub_nonneg.mpr one_le_physicalFrequencyScale) (sq_nonneg ω),
    mul_nonneg (sq_nonneg (physicalFrequencyScale - 1)) (sq_nonneg ω)]

theorem h2N2_le (U : H2) : h2N2 U ≤ physicalFrequencyScale ^ 2 * ‖U‖ := by
  suffices h : ‖fourierL2 (h2Jphys U)‖ ≤ physicalFrequencyScale ^ 2 * ‖fourierL2 U.toLp‖ by
    simpa only [LinearIsometryEquiv.norm_map, BesselPotentialSpace.norm_toLp_eq, h2N2] using h
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_fourierL2_h2Jphys U, coeFn_fourierL2_h2Coordinate U] with ω hJ hstd
  simpa only [hJ, hstd, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (h2PhysicalWeight_pos ω).le,
    Real.norm_of_nonneg (h2Denominator_pos ω).le, mul_assoc] using
    mul_le_mul_of_nonneg_right (h2PhysicalWeight_le ω) (norm_nonneg (fourierL2 (h2ToL2 U) ω))

theorem norm_le_h2N2 (U : H2) : ‖U‖ ≤ h2N2 U := by
  suffices h : ‖fourierL2 U.toLp‖ ≤ 1 * ‖fourierL2 (h2Jphys U)‖ by
    simpa only [LinearIsometryEquiv.norm_map, BesselPotentialSpace.norm_toLp_eq, one_mul, h2N2] using h
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_fourierL2_h2Jphys U, coeFn_fourierL2_h2Coordinate U] with ω hJ hstd
  simpa only [hJ, hstd, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (h2PhysicalWeight_pos ω).le,
    Real.norm_of_nonneg (h2Denominator_pos ω).le, one_mul] using
    mul_le_mul_of_nonneg_right (h2StandardWeight_le_physical ω)
      (norm_nonneg (fourierL2 (h2ToL2 U) ω))

theorem norm_sq_physicalDerivative (ω : ℝ) (z : ℂ) :
    ‖(2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * z‖ ^ 2 =
      physicalFrequencyScale ^ 2 * ω ^ 2 * ‖z‖ ^ 2 := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, mul_pow, sq_abs,
    physicalFrequencyScale]
  norm_num

theorem norm_sq_physicalSecondDerivative (ω : ℝ) (z : ℂ) :
    ‖(-((physicalFrequencyScale : ℂ) ^ 2 * (ω : ℂ) ^ 2)) * z‖ ^ 2 =
      (physicalFrequencyScale ^ 2 * ω ^ 2) ^ 2 * ‖z‖ ^ 2 := by
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow]

theorem h2PhysicalIntegrand_eq_derivatives_ae (U : H2) :
    h2PhysicalIntegrand U =ᵐ[volume] fun ω =>
      ‖fourierL2 (h2ToL2 U) ω‖ ^ 2 + 2 * ‖fourierL2 (h2D1 U) ω‖ ^ 2 +
        ‖fourierL2 (h2D2 U) ω‖ ^ 2 := by
  filter_upwards [coeFn_fourierL2_h2D1 U, coeFn_fourierL2_h2D2 U] with ω h1 h2
  rw [h1, h2, norm_sq_physicalDerivative, norm_sq_physicalSecondDerivative, h2PhysicalIntegrand]
  ring

theorem h2N2_sq_eq_derivative_norms (U : H2) :
    h2N2 U ^ 2 = ‖h2ToL2 U‖ ^ 2 + 2 * ‖h2D1 U‖ ^ 2 + ‖h2D2 U‖ ^ 2 := by
  rw [h2N2_sq_eq_integral, integral_congr_ae (h2PhysicalIntegrand_eq_derivatives_ae U)]
  have h01 : Integrable (fun ω : ℝ => ‖fourierL2 (h2ToL2 U) ω‖ ^ 2 +
      2 * ‖fourierL2 (h2D1 U) ω‖ ^ 2) volume := by
    simpa only [Pi.add_apply] using!
      ((Lp.memLp (fourierL2 (h2ToL2 U))).norm.integrable_sq.add
        ((Lp.memLp (fourierL2 (h2D1 U))).norm.integrable_sq.const_mul 2))
  rw [integral_add h01 (Lp.memLp (fourierL2 (h2D2 U))).norm.integrable_sq,
    integral_add (Lp.memLp (fourierL2 (h2ToL2 U))).norm.integrable_sq
      ((Lp.memLp (fourierL2 (h2D1 U))).norm.integrable_sq.const_mul 2),
    integral_const_mul]
  simp only [← l2_norm_sq_eq_integral, LinearIsometryEquiv.norm_map]

end KS
