module

public import KS.Foundations.H1Symbols
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Tactic.NormNum

/-! # Physical L² projections and real scalars on the Bessel H¹ space -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter LineDeriv
open scoped ENNReal NNReal

namespace KS

abbrev H1 := BesselPotentialSpace ℝ ℂ 1 2

/-- The real normed space uses the existing action on BesselPotentialSpace. -/
instance instH1RealNormedSpace : NormedSpace ℝ H1 where
  toModule := (BesselPotentialSpace.injective_toLp ℝ ℂ 1 2).module ℝ
    ({ toFun := fun U => U.toLp
       map_zero' := BesselPotentialSpace.toLp_zero
       map_add' := BesselPotentialSpace.toLp_add } : H1 →+ L2)
    (fun r U => BesselPotentialSpace.toLp_smul r U)
  norm_smul_le r U := by
    simpa only [← BesselPotentialSpace.toLp_smul, BesselPotentialSpace.norm_toLp_eq] using
      norm_smul_le r U.toLp

instance instH1RealComplexScalarTower : IsScalarTower ℝ ℂ H1 where
  smul_assoc r z U :=
    BesselPotentialSpace.injective_toLp ℝ ℂ 1 2 (smul_assoc r z U.toLp)

theorem h1_real_smul_eq_complex (r : ℝ) (U : H1) : r • U = (r : ℂ) • U :=
  BesselPotentialSpace.injective_toLp ℝ ℂ 1 2 (RCLike.real_smul_eq_coe_smul (K := ℂ) r U.toLp)

def h1ToL2 : H1 →L[ℂ] L2 :=
  boundedFourierMultiplier h1Rho h1Rho_memLp_top ∘L
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 1 2).toLinearIsometry.toContinuousLinearMap

def h1D1 : H1 →L[ℂ] L2 :=
  boundedFourierMultiplier h1Q1 h1Q1_memLp_top ∘L
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 1 2).toLinearIsometry.toContinuousLinearMap

theorem h1ToL2_apply (U : H1) : h1ToL2 U = boundedFourierMultiplier h1Rho h1Rho_memLp_top U.toLp := by
  simp [h1ToL2]

theorem h1D1_apply (U : H1) : h1D1 U = boundedFourierMultiplier h1Q1 h1Q1_memLp_top U.toLp := by
  simp [h1D1]

theorem besselPotential_neg_one_eq :
    TemperedDistribution.besselPotential ℝ ℂ (-1) =
      TemperedDistribution.fourierMultiplierCLM ℂ h1Rho := by
  rw [TemperedDistribution.besselPotential]
  exact congrArg (TemperedDistribution.fourierMultiplierCLM ℂ)
    (funext (fun ω => by norm_num [h1Rho, Real.norm_eq_abs, sq_abs]))

theorem h1ToL2_toDistribution (U : H1) :
    (h1ToL2 U : 𝓢'(ℝ, ℂ)) = U.toDistr := by
  rw [h1ToL2_apply, boundedFourierMultiplier_toDistribution h1Rho h1Rho_memLp_top
    hasTemperateGrowth_h1Rho, ← besselPotential_neg_one_eq]
  exact BesselPotentialSpace.besselPotential_neg_toLp_eq (f := U)

theorem h1ToL2_injective : Function.Injective h1ToL2 :=
  fun U V h => BesselPotentialSpace.ext ((h1ToL2_toDistribution U).symm.trans
    ((congrArg (fun f : L2 => (f : 𝓢'(ℝ, ℂ))) h).trans (h1ToL2_toDistribution V)))

theorem coeFn_fourierL2_h1ToL2 (U : H1) :
    fourierL2 (h1ToL2 U) =ᵐ[volume] fun ω => h1Rho ω * fourierL2 U.toLp ω := by
  simpa only [h1ToL2_apply] using
    coeFn_fourierL2_boundedFourierMultiplier h1Rho h1Rho_memLp_top U.toLp

theorem coeFn_fourierL2_h1D1_coordinate (U : H1) :
    fourierL2 (h1D1 U) =ᵐ[volume] fun ω => h1Q1 ω * fourierL2 U.toLp ω := by
  simpa only [h1D1_apply] using
    coeFn_fourierL2_boundedFourierMultiplier h1Q1 h1Q1_memLp_top U.toLp

theorem coeFn_fourierL2_h1D1 (U : H1) :
    fourierL2 (h1D1 U) =ᵐ[volume] fun ω =>
      (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) * fourierL2 (h1ToL2 U) ω := by
  filter_upwards [coeFn_fourierL2_h1D1_coordinate U, coeFn_fourierL2_h1ToL2 U] with ω h₁ h₀
  simp only [h₁, h₀, h1Q1_eq_physicalDerivative, mul_assoc]

theorem h1D1_toDistribution (U : H1) :
    (h1D1 U : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (h1ToL2 U : 𝓢'(ℝ, ℂ)) := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (distribution_derivative_fourierL2_symm (fourierL2 (h1ToL2 U)) (fourierL2 (h1D1 U))
      (coeFn_fourierL2_h1D1 U)).symm

theorem norm_h1ToL2_le (U : H1) : ‖h1ToL2 U‖ ≤ ‖U‖ := by
  simpa only [h1ToL2_apply, one_mul, BesselPotentialSpace.norm_toLp_eq] using
    norm_boundedFourierMultiplier_apply_le h1Rho h1Rho_memLp_top 1 norm_h1Rho_le U.toLp

theorem norm_h1D1_le (U : H1) : ‖h1D1 U‖ ≤ physicalFrequencyScale * ‖U‖ := by
  simpa only [h1D1_apply, BesselPotentialSpace.norm_toLp_eq] using
    norm_boundedFourierMultiplier_apply_le h1Q1 h1Q1_memLp_top _ norm_h1Q1_le U.toLp

theorem norm_h1ToL2 : ‖h1ToL2‖ ≤ 1 :=
  h1ToL2.opNorm_le_bound zero_le_one (fun U => (norm_h1ToL2_le U).trans_eq (one_mul ‖U‖).symm)

theorem norm_h1D1 : ‖h1D1‖ ≤ physicalFrequencyScale :=
  h1D1.opNorm_le_bound physicalFrequencyScale_pos.le norm_h1D1_le

end KS
