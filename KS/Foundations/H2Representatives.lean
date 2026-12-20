module

public import KS.Foundations.H2Embedding
public import KS.Fourier.InverseL1Fourier
public import KS.Regularity.NonlinearSpatial
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Quantitative bounded C¹ representatives of Bessel H² functions -/

@[expose] public section
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ENNReal BoundedContinuousFunction

namespace KS

theorem integrable_h2InverseWeight : Integrable (fun ω : ℝ => (1 + ω ^ 2)⁻¹) volume := by
  simpa only [Real.norm_eq_abs, sq_abs, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    using (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) (r := 2) (by simp))

theorem h2Rho_memLp_two : MemLp h2Rho 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm continuous_h2Rho.aestronglyMeasurable).mpr
  refine integrable_h2InverseWeight.mono' (continuous_h2Rho.norm.pow 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← norm_h2Rho ω, pow_two]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_h2Rho_le ω)

theorem h2Q1_memLp_two : MemLp h2Q1 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm continuous_h2Q1.aestronglyMeasurable).mpr
  refine (integrable_h2InverseWeight.const_mul (physicalFrequencyScale ^ 2)).mono'
    (continuous_h2Q1.norm.pow 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_h2Q1]
    simp only [mul_pow, sq_abs, div_eq_mul_inv]
    calc
      _ = physicalFrequencyScale ^ 2 * (ω ^ 2 * (1 + ω ^ 2)⁻¹) * (1 + ω ^ 2)⁻¹ := by ring
      _ ≤ _ := by
        have hw : ω ^ 2 * (1 + ω ^ 2)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (h2Denominator_pos ω)]
          exact le_add_of_nonneg_left zero_le_one
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw (sq_nonneg physicalFrequencyScale))
          (inv_nonneg.mpr (h2Denominator_pos ω).le)

def h2RhoL2 : L2 := h2Rho_memLp_two.toLp h2Rho

def h2Q1L2 : L2 := h2Q1_memLp_two.toLp h2Q1

def h2RepresentativeConstant0 : ℝ := ‖h2RhoL2‖

def h2RepresentativeConstant1 : ℝ := ‖h2Q1L2‖

def h2FrequencyL1 (a : L2) : H2 →L[ℂ] L1 :=
  productL1 a ∘L fourierL2.toLinearIsometry.toContinuousLinearMap ∘L
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).toLinearIsometry.toContinuousLinearMap

theorem h2FrequencyL1_apply (a : L2) (U : H2) :
    h2FrequencyL1 a U = productL1 a (fourierL2 U.toLp) := by
  simp only [h2FrequencyL1, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply]

theorem norm_h2FrequencyL1_le (a : L2) (U : H2) :
    ‖h2FrequencyL1 a U‖ ≤ ‖a‖ * ‖U‖ := by
  simpa only [h2FrequencyL1_apply, LinearIsometryEquiv.norm_map, BesselPotentialSpace.norm_toLp_eq]
    using norm_productL1_le a (fourierL2 U.toLp)

theorem h2FrequencyL1_rho_ae (U : H2) :
    (h2FrequencyL1 h2RhoL2 U : ℝ → ℂ) =ᵐ[volume] fourierL2 (h2ToL2 U) := by
  rw [h2FrequencyL1_apply]
  filter_upwards [coeFn_productL1 h2RhoL2 (fourierL2 U.toLp), h2Rho_memLp_two.coeFn_toLp,
    coeFn_fourierL2_h2ToL2 U] with ω hprod hrho hF
  rw [hprod, show h2RhoL2 ω = h2Rho ω from hrho, hF]

theorem h2FrequencyL1_q1_ae (U : H2) :
    (h2FrequencyL1 h2Q1L2 U : ℝ → ℂ) =ᵐ[volume] fourierL2 (h2D1 U) := by
  rw [h2FrequencyL1_apply]
  filter_upwards [coeFn_productL1 h2Q1L2 (fourierL2 U.toLp), h2Q1_memLp_two.coeFn_toLp,
    coeFn_fourierL2_h2D1_coordinate U] with ω hprod hq hF
  rw [hprod, show h2Q1L2 ω = h2Q1 ω from hq, hF]

def h2Representative0 : H2 →L[ℂ] (ℝ →ᵇ ℂ) := fourierInvL1 ∘L h2FrequencyL1 h2RhoL2

def h2Representative1 : H2 →L[ℂ] (ℝ →ᵇ ℂ) := fourierInvL1 ∘L h2FrequencyL1 h2Q1L2

theorem h2Representative0_apply (U : H2) (x : ℝ) :
    h2Representative0 U x = 𝓕⁻ (h2FrequencyL1 h2RhoL2 U : ℝ → ℂ) x :=
  fourierInvL1_apply (h2FrequencyL1 h2RhoL2 U) x

theorem h2Representative1_apply (U : H2) (x : ℝ) :
    h2Representative1 U x = 𝓕⁻ (h2FrequencyL1 h2Q1L2 U : ℝ → ℂ) x :=
  fourierInvL1_apply (h2FrequencyL1 h2Q1L2 U) x

theorem h2Representative0_ae (U : H2) :
    (h2Representative0 U : ℝ → ℂ) =ᵐ[volume] h2ToL2 U := by
  simpa only [h2Representative0, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.symm_apply_apply] using
    coeFn_fourierInvL1_eq_fourierInvL2 _ _ (h2FrequencyL1_rho_ae U)

theorem h2Representative1_ae (U : H2) :
    (h2Representative1 U : ℝ → ℂ) =ᵐ[volume] h2D1 U := by
  simpa only [h2Representative1, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.symm_apply_apply] using
    coeFn_fourierInvL1_eq_fourierInvL2 _ _ (h2FrequencyL1_q1_ae U)

theorem norm_h2Representative0_le (U : H2) :
    ‖h2Representative0 U‖ ≤ h2RepresentativeConstant0 * ‖U‖ :=
  (norm_fourierInvL1_le _).trans (norm_h2FrequencyL1_le _ U)

theorem norm_h2Representative1_le (U : H2) :
    ‖h2Representative1 U‖ ≤ h2RepresentativeConstant1 * ‖U‖ :=
  (norm_fourierInvL1_le _).trans (norm_h2FrequencyL1_le _ U)

theorem norm_h2Representatives_le (U : H2) :
    ‖h2Representative0 U‖ + ‖h2Representative1 U‖ ≤
      (h2RepresentativeConstant0 + h2RepresentativeConstant1) * ‖U‖ := by
  rw [add_mul]
  exact add_le_add (norm_h2Representative0_le U) (norm_h2Representative1_le U)

theorem h2FrequencyL1_q1_eq_moment (U : H2) :
    (h2FrequencyL1 h2Q1L2 U : ℝ → ℂ) =ᵐ[volume] fun ω =>
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * h2FrequencyL1 h2RhoL2 U ω := by
  filter_upwards [h2FrequencyL1_q1_ae U, h2FrequencyL1_rho_ae U, coeFn_fourierL2_h2D1 U]
    with ω hq hr hd
  rw [hq, hd, hr]

theorem integrable_h2FrequencyL1_moment (U : H2) :
    Integrable (fun ω : ℝ => ω • h2FrequencyL1 h2RhoL2 U ω) volume := by
  let k : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply ((MeasureTheory.L1.integrable_coeFn (h2FrequencyL1 h2Q1L2 U)).const_mul k⁻¹).congr
  filter_upwards [h2FrequencyL1_q1_eq_moment U] with ω hω
  rw [hω, RCLike.real_smul_eq_coe_mul]
  change k⁻¹ * (k * (ω : ℂ) * h2FrequencyL1 h2RhoL2 U ω) = _
  simp only [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rfl

theorem hasDerivAt_h2Representative0 (U : H2) (x : ℝ) :
    HasDerivAt (h2Representative0 U : ℝ → ℂ) (h2Representative1 U x) x := by
  have h0 : (h2Representative0 U : ℝ → ℂ) = 𝓕⁻ (h2FrequencyL1 h2RhoL2 U : ℝ → ℂ) :=
    funext (h2Representative0_apply U)
  rw [h0, h2Representative1_apply, Real.fourierInv_congr_ae (h2FrequencyL1_q1_eq_moment U) x]
  exact hasDerivAt_fourierInv_complex (MeasureTheory.L1.integrable_coeFn _) (integrable_h2FrequencyL1_moment U) x

theorem contDiff_h2Representative0 (U : H2) : ContDiff ℝ 1 (h2Representative0 U : ℝ → ℂ) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun x => (hasDerivAt_h2Representative0 U x).differentiableAt,
      (h2Representative1 U).continuous.congr (fun x => (hasDerivAt_h2Representative0 U x).deriv.symm)⟩

end KS
