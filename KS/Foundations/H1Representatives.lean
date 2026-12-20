module

public import KS.Foundations.H1Characterization
public import KS.Foundations.H2Representatives
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum

/-! # The bounded continuous physical representative of a Bessel H¹ function -/

@[expose] public section
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped ENNReal BoundedContinuousFunction

namespace KS

theorem h1Rho_memLp_two : MemLp h1Rho 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm continuous_h1Rho.aestronglyMeasurable).mpr
  refine integrable_h2InverseWeight.congr (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [norm_h1Rho, ← Real.rpow_mul_natCast (h2Denominator_pos ω).le (-(1 / 2 : ℝ)) 2]
  norm_num [Real.rpow_neg_one]

def h1RhoL2 : L2 := h1Rho_memLp_two.toLp h1Rho

theorem coeFn_h1RhoL2 : (h1RhoL2 : ℝ → ℂ) =ᵐ[volume] h1Rho :=
  h1Rho_memLp_two.coeFn_toLp

/-- The actual physical Fourier spectrum, as an L¹ function. -/
def h1FrequencyL1 : H1 →L[ℂ] L1 :=
  productL1 h1RhoL2 ∘L fourierL2.toLinearIsometry.toContinuousLinearMap ∘L
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 1 2).toLinearIsometry.toContinuousLinearMap

theorem h1FrequencyL1_apply (U : H1) :
    h1FrequencyL1 U = productL1 h1RhoL2 (fourierL2 U.toLp) := by
  unfold h1FrequencyL1
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply]

theorem h1FrequencyL1_ae (U : H1) :
    (h1FrequencyL1 U : ℝ → ℂ) =ᵐ[volume] fourierL2 (h1ToL2 U) := by
  rw [h1FrequencyL1_apply]
  filter_upwards [coeFn_productL1 h1RhoL2 (fourierL2 U.toLp), coeFn_h1RhoL2,
    coeFn_fourierL2_h1ToL2 U] with ω hprod hρ hF
  rw [hprod, show h1RhoL2 ω = h1Rho ω from hρ, hF]

/-- Inverting the physical L¹ spectrum gives a bounded continuous representative. -/
def h1Representative : H1 →L[ℂ] (ℝ →ᵇ ℂ) :=
  fourierInvL1 ∘L h1FrequencyL1

theorem h1Representative_apply (U : H1) (x : ℝ) :
    h1Representative U x = 𝓕⁻ (h1FrequencyL1 U : ℝ → ℂ) x :=
  fourierInvL1_apply (h1FrequencyL1 U) x

theorem h1Representative_ae (U : H1) :
    (h1Representative U : ℝ → ℂ) =ᵐ[volume] h1ToL2 U := by
  have h := coeFn_fourierInvL1_eq_fourierInvL2 (h1FrequencyL1 U) (fourierL2 (h1ToL2 U))
    (h1FrequencyL1_ae U)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

/-- Evaluation of this representative at a fixed spatial point. -/
def h1PointEval (x : ℝ) : H1 →L[ℂ] ℂ :=
  BoundedContinuousFunction.evalCLM ℂ x ∘L h1Representative

theorem h1PointEval_apply (x : ℝ) (U : H1) :
    h1PointEval x U = h1Representative U x :=
  rfl

theorem norm_h1Representative_le (U : H1) :
    ‖h1Representative U‖ ≤ ‖h1RhoL2‖ * ‖U‖ := by
  calc
    ‖h1Representative U‖ ≤ ‖h1FrequencyL1 U‖ := norm_fourierInvL1_le _
    _ = ‖productL1 h1RhoL2 (fourierL2 U.toLp)‖ := congrArg norm (h1FrequencyL1_apply U)
    _ ≤ ‖h1RhoL2‖ * ‖fourierL2 U.toLp‖ := norm_productL1_le _ _
    _ = _ := by rw [LinearIsometryEquiv.norm_map, BesselPotentialSpace.norm_toLp_eq]

theorem norm_h1PointEval_apply_le (x : ℝ) (U : H1) :
    ‖h1PointEval x U‖ ≤ ‖h1RhoL2‖ * ‖U‖ :=
  ((h1Representative U).norm_coe_le_norm x).trans (norm_h1Representative_le U)

theorem h1Representative_eq_h2Representative0 (U : H1) (V : H2)
    (hUV : h1ToL2 U = h2ToL2 V) :
    h1Representative U = h2Representative0 V := by
  have hU := h1Representative_ae U
  rw [hUV] at hU
  have h : (h1Representative U : ℝ → ℂ) = (h2Representative0 V : ℝ → ℂ) :=
    Measure.eq_of_ae_eq (hU.trans (h2Representative0_ae V).symm)
      (h1Representative U).continuous (h2Representative0 V).continuous
  exact BoundedContinuousFunction.ext (congrFun h)

theorem h1Representative_h1GraphLift_h2 (V : H2) :
    h1Representative (h1GraphLift (h2ToL2 V, h2D1 V)) = h2Representative0 V :=
  h1Representative_eq_h2Representative0 _ V
    (h1ToL2_h1GraphLift (h2ToL2 V) (h2D1 V) (h2D1_toDistribution V).symm)

theorem h1Representative_star_fixed (U : H1) (hU : star (h1ToL2 U) = h1ToL2 U) (x : ℝ) :
    star (h1Representative U x) = h1Representative U x := by
  have hstar := Lp.coeFn_star (h1ToL2 U)
  rw [hU] at hstar
  have hae : (fun y : ℝ => star (h1Representative U y)) =ᵐ[volume] (h1Representative U : ℝ → ℂ) := by
    filter_upwards [h1Representative_ae U, hstar] with y hy hsy
    rw [hy]
    exact hsy.symm
  exact congrFun (Measure.eq_of_ae_eq hae (h1Representative U).continuous.star
    (h1Representative U).continuous) x

end KS
