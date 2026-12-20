module

public import KS.Foundations.H2Symbols
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual L² functions and weak derivatives of Bessel H² elements -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter LineDeriv
open scoped ENNReal NNReal

namespace KS

abbrev H2 := BesselPotentialSpace ℝ ℂ 2 2

def h2ToL2 : H2 →L[ℂ] L2 :=
  boundedFourierMultiplier h2Rho h2Rho_memLp_top ∘L
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).toLinearIsometry.toContinuousLinearMap

def h2D1 : H2 →L[ℂ] L2 :=
  boundedFourierMultiplier h2Q1 h2Q1_memLp_top ∘L
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).toLinearIsometry.toContinuousLinearMap

def h2D2 : H2 →L[ℂ] L2 :=
  boundedFourierMultiplier h2Q2 h2Q2_memLp_top ∘L
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).toLinearIsometry.toContinuousLinearMap

theorem h2ToL2_apply (U : H2) : h2ToL2 U = boundedFourierMultiplier h2Rho h2Rho_memLp_top U.toLp := by
  simp [h2ToL2]

theorem h2D1_apply (U : H2) : h2D1 U = boundedFourierMultiplier h2Q1 h2Q1_memLp_top U.toLp := by
  simp [h2D1]

theorem h2D2_apply (U : H2) : h2D2 U = boundedFourierMultiplier h2Q2 h2Q2_memLp_top U.toLp := by
  simp [h2D2]

theorem norm_h2ToL2_le (U : H2) : ‖h2ToL2 U‖ ≤ ‖U‖ := by
  simpa only [h2ToL2_apply, one_mul, BesselPotentialSpace.norm_toLp_eq] using
    norm_boundedFourierMultiplier_apply_le h2Rho h2Rho_memLp_top 1 norm_h2Rho_le U.toLp

theorem norm_h2D1_le (U : H2) : ‖h2D1 U‖ ≤ physicalFrequencyScale * ‖U‖ := by
  simpa only [h2D1_apply, BesselPotentialSpace.norm_toLp_eq] using
    norm_boundedFourierMultiplier_apply_le h2Q1 h2Q1_memLp_top _ norm_h2Q1_le U.toLp

theorem norm_h2D2_le (U : H2) : ‖h2D2 U‖ ≤ physicalFrequencyScale ^ 2 * ‖U‖ := by
  simpa only [h2D2_apply, BesselPotentialSpace.norm_toLp_eq] using
    norm_boundedFourierMultiplier_apply_le h2Q2 h2Q2_memLp_top _ norm_h2Q2_le U.toLp

theorem besselPotential_neg_two_eq :
    TemperedDistribution.besselPotential ℝ ℂ (-2) =
      TemperedDistribution.fourierMultiplierCLM ℂ h2Rho := by
  rw [TemperedDistribution.besselPotential]
  exact congrArg (TemperedDistribution.fourierMultiplierCLM ℂ)
    (funext (fun ω => by norm_num [h2Rho, Real.norm_eq_abs, sq_abs, Real.rpow_neg_one]))

theorem h2ToL2_toDistribution (U : H2) : (h2ToL2 U : 𝓢'(ℝ, ℂ)) = U.toDistr := by
  rw [h2ToL2_apply, boundedFourierMultiplier_toDistribution h2Rho h2Rho_memLp_top
    hasTemperateGrowth_h2Rho, ← besselPotential_neg_two_eq]
  exact BesselPotentialSpace.besselPotential_neg_toLp_eq (f := U)

theorem h2ToL2_injective : Function.Injective h2ToL2 :=
  fun U V h => BesselPotentialSpace.ext ((h2ToL2_toDistribution U).symm.trans
    ((congrArg (fun f : L2 => (f : 𝓢'(ℝ, ℂ))) h).trans (h2ToL2_toDistribution V)))

theorem coeFn_fourierL2_h2ToL2 (U : H2) :
    fourierL2 (h2ToL2 U) =ᵐ[volume] fun ω => h2Rho ω * fourierL2 U.toLp ω := by
  simpa only [h2ToL2_apply] using
    coeFn_fourierL2_boundedFourierMultiplier h2Rho h2Rho_memLp_top U.toLp

theorem coeFn_fourierL2_h2D1_coordinate (U : H2) :
    fourierL2 (h2D1 U) =ᵐ[volume] fun ω => h2Q1 ω * fourierL2 U.toLp ω := by
  simpa only [h2D1_apply] using
    coeFn_fourierL2_boundedFourierMultiplier h2Q1 h2Q1_memLp_top U.toLp

theorem coeFn_fourierL2_h2D2_coordinate (U : H2) :
    fourierL2 (h2D2 U) =ᵐ[volume] fun ω => h2Q2 ω * fourierL2 U.toLp ω := by
  simpa only [h2D2_apply] using
    coeFn_fourierL2_boundedFourierMultiplier h2Q2 h2Q2_memLp_top U.toLp

theorem h2Q1_eq_physicalDerivative (ω : ℝ) :
    h2Q1 ω = (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * h2Rho ω := by
  simp only [h2Q1, physicalFrequencyScale, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem h2Q2_eq_physicalDerivative_h2Q1 (ω : ℝ) :
    h2Q2 ω = (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * h2Q1 ω := by
  simp only [h2Q2, h2Q1, physicalFrequencyScale, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf
  simp only [Complex.I_sq, mul_neg_one, neg_mul]

theorem coeFn_fourierL2_h2D1 (U : H2) :
    fourierL2 (h2D1 U) =ᵐ[volume] fun ω =>
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * fourierL2 (h2ToL2 U) ω := by
  filter_upwards [coeFn_fourierL2_h2D1_coordinate U, coeFn_fourierL2_h2ToL2 U] with ω h1 h0
  simp only [h1, h0, h2Q1_eq_physicalDerivative, mul_assoc]

theorem coeFn_fourierL2_h2D2_from_D1 (U : H2) :
    fourierL2 (h2D2 U) =ᵐ[volume] fun ω =>
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * fourierL2 (h2D1 U) ω := by
  filter_upwards [coeFn_fourierL2_h2D2_coordinate U, coeFn_fourierL2_h2D1_coordinate U] with ω h2 h1
  simp only [h2, h1, h2Q2_eq_physicalDerivative_h2Q1, mul_assoc]

theorem coeFn_fourierL2_h2D2 (U : H2) :
    fourierL2 (h2D2 U) =ᵐ[volume] fun ω =>
      -((physicalFrequencyScale : ℂ) ^ 2 * (ω : ℂ) ^ 2) * fourierL2 (h2ToL2 U) ω := by
  filter_upwards [coeFn_fourierL2_h2D2_coordinate U, coeFn_fourierL2_h2ToL2 U] with ω h2 h0
  simp only [h2, h0, h2Q2, mul_assoc]

theorem h2D1_toDistribution (U : H2) :
    (h2D1 U : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (h2ToL2 U : 𝓢'(ℝ, ℂ)) := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (distribution_derivative_fourierL2_symm (fourierL2 (h2ToL2 U)) (fourierL2 (h2D1 U))
      (coeFn_fourierL2_h2D1 U)).symm

theorem h2D2_toDistribution_D1 (U : H2) :
    (h2D2 U : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (h2D1 U : 𝓢'(ℝ, ℂ)) := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (distribution_derivative_fourierL2_symm (fourierL2 (h2D1 U)) (fourierL2 (h2D2 U))
      (coeFn_fourierL2_h2D2_from_D1 U)).symm

theorem h2D2_toDistribution (U : H2) :
    (h2D2 U : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (h2ToL2 U : 𝓢'(ℝ, ℂ))) := by
  rw [h2D2_toDistribution_D1, h2D1_toDistribution]

theorem norm_h2ToL2 : ‖h2ToL2‖ ≤ 1 :=
  h2ToL2.opNorm_le_bound zero_le_one (fun U => (norm_h2ToL2_le U).trans_eq (one_mul ‖U‖).symm)

theorem norm_h2D1 : ‖h2D1‖ ≤ physicalFrequencyScale :=
  h2D1.opNorm_le_bound physicalFrequencyScale_pos.le norm_h2D1_le

theorem norm_h2D2 : ‖h2D2‖ ≤ physicalFrequencyScale ^ 2 :=
  h2D2.opNorm_le_bound (sq_nonneg _) norm_h2D2_le

end KS
