module

public import KS.Foundations.H1Embedding
public import KS.Foundations.H2Embedding
import Mathlib.Tactic.NormNum

/-! # Physical height and slope projections from Bessel H³ -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped ENNReal

namespace KS

abbrev H3 := BesselPotentialSpace ℝ ℂ 3 2

/-- The same physical height, viewed in Bessel H¹. -/
def h3ToH1 : H3 →L[ℂ] H1 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 1 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    boundedFourierMultiplier h2Rho h2Rho_memLp_top ∘L
      (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 3 2).toLinearIsometry.toContinuousLinearMap

/-- The physical L² height. -/
def h3ToL2 : H3 →L[ℂ] L2 := h1ToL2 ∘L h3ToH1

/-- The physical first derivative, viewed in Bessel H². -/
def h3D1ToH2 : H3 →L[ℂ] H2 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    boundedFourierMultiplier h1Q1 h1Q1_memLp_top ∘L
      (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 3 2).toLinearIsometry.toContinuousLinearMap

theorem h3ToH1_toLp (V : H3) :
    (h3ToH1 V).toLp = boundedFourierMultiplier h2Rho h2Rho_memLp_top V.toLp := by
  simp only [h3ToH1, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
    BesselPotentialSpace.toLpₗᵢ_apply]

theorem h3D1ToH2_toLp (V : H3) :
    (h3D1ToH2 V).toLp = boundedFourierMultiplier h1Q1 h1Q1_memLp_top V.toLp := by
  simp only [h3D1ToH2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
    BesselPotentialSpace.toLpₗᵢ_apply]

theorem h3ToH1_toDistr (V : H3) : (h3ToH1 V).toDistr = V.toDistr := by
  calc
    (h3ToH1 V).toDistr =
      TemperedDistribution.besselPotential ℝ ℂ (-1) ((h3ToH1 V).toLp : 𝓢'(ℝ, ℂ)) :=
      (BesselPotentialSpace.besselPotential_neg_toLp_eq (f := h3ToH1 V)).symm
    _ = TemperedDistribution.besselPotential ℝ ℂ (-1)
      (TemperedDistribution.besselPotential ℝ ℂ (-2) (V.toLp : 𝓢'(ℝ, ℂ))) := by
      rw [h3ToH1_toLp, boundedFourierMultiplier_toDistribution h2Rho h2Rho_memLp_top
        hasTemperateGrowth_h2Rho, ← besselPotential_neg_two_eq]
    _ = TemperedDistribution.besselPotential ℝ ℂ (-3) (V.toLp : 𝓢'(ℝ, ℂ)) := by
      rw [TemperedDistribution.besselPotential_besselPotential_apply]
      norm_num
    _ = V.toDistr := BesselPotentialSpace.besselPotential_neg_toLp_eq (f := V)

theorem h3ToL2_toDistribution (V : H3) : (h3ToL2 V : 𝓢'(ℝ, ℂ)) = V.toDistr :=
  (h1ToL2_toDistribution (h3ToH1 V)).trans (h3ToH1_toDistr V)

theorem h3ToL2_injective : Function.Injective h3ToL2 :=
  fun U V h => BesselPotentialSpace.ext ((h3ToL2_toDistribution U).symm.trans
    ((congrArg (fun f : L2 => (f : 𝓢'(ℝ, ℂ))) h).trans (h3ToL2_toDistribution V)))

theorem h3ToH1_injective : Function.Injective h3ToH1 :=
  fun _ _ h => h3ToL2_injective (congrArg h1ToL2 h)

theorem coeFn_fourierL2_h3ToH1_coordinate (V : H3) :
    fourierL2 (h3ToH1 V).toLp =ᵐ[volume] fun ω => h2Rho ω * fourierL2 V.toLp ω := by
  rw [h3ToH1_toLp]
  exact coeFn_fourierL2_boundedFourierMultiplier h2Rho h2Rho_memLp_top V.toLp

theorem h1D1_h3ToH1 (V : H3) : h1D1 (h3ToH1 V) = h2ToL2 (h3D1ToH2 V) := by
  have hD : fourierL2 (h3D1ToH2 V).toLp =ᵐ[volume] fun ω => h1Q1 ω * fourierL2 V.toLp ω := by
    rw [h3D1ToH2_toLp]
    exact coeFn_fourierL2_boundedFourierMultiplier h1Q1 h1Q1_memLp_top V.toLp
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_h1D1_coordinate (h3ToH1 V), coeFn_fourierL2_h2ToL2 (h3D1ToH2 V),
    coeFn_fourierL2_h3ToH1_coordinate V, hD] with ω h₁ h₂ hE hDω
  rw [h₁, h₂, hE, hDω, ← mul_assoc, ← mul_assoc, mul_comm (h1Q1 ω) (h2Rho ω)]

theorem h3D1ToH2_toDistribution (V : H3) :
    ∂_{(1 : ℝ)} (h3ToL2 V : 𝓢'(ℝ, ℂ)) = (h2ToL2 (h3D1ToH2 V) : 𝓢'(ℝ, ℂ)) := by
  change ∂_{(1 : ℝ)} (h1ToL2 (h3ToH1 V) : 𝓢'(ℝ, ℂ)) = _
  rw [← h1D1_toDistribution, h1D1_h3ToH1]

theorem h3D1ToH2_toDistr (V : H3) :
    (h3D1ToH2 V).toDistr = ∂_{(1 : ℝ)} V.toDistr := by
  rw [← h2ToL2_toDistribution, ← h3D1ToH2_toDistribution, h3ToL2_toDistribution]

theorem coeFn_fourierL2_h3ToL2 (V : H3) :
    fourierL2 (h3ToL2 V) =ᵐ[volume] fun ω => (h1Rho ω * h2Rho ω) * fourierL2 V.toLp ω := by
  change fourierL2 (h1ToL2 (h3ToH1 V)) =ᵐ[volume] _
  filter_upwards [coeFn_fourierL2_h1ToL2 (h3ToH1 V), coeFn_fourierL2_h3ToH1_coordinate V]
    with ω h₁ h₂
  rw [h₁, h₂, mul_assoc]

theorem norm_h3ToH1_le (V : H3) : ‖h3ToH1 V‖ ≤ ‖V‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq (h3ToH1 V), h3ToH1_toLp]
  simpa only [one_mul, BesselPotentialSpace.norm_toLp_eq] using
    norm_boundedFourierMultiplier_apply_le h2Rho h2Rho_memLp_top 1 norm_h2Rho_le V.toLp

theorem norm_h3ToL2_le (V : H3) : ‖h3ToL2 V‖ ≤ ‖V‖ :=
  (norm_h1ToL2_le (h3ToH1 V)).trans (norm_h3ToH1_le V)

theorem norm_h3D1ToH2_le (V : H3) : ‖h3D1ToH2 V‖ ≤ physicalFrequencyScale * ‖V‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq (h3D1ToH2 V), h3D1ToH2_toLp]
  simpa only [BesselPotentialSpace.norm_toLp_eq] using
    norm_boundedFourierMultiplier_apply_le h1Q1 h1Q1_memLp_top _ norm_h1Q1_le V.toLp

theorem norm_h3ToH1 : ‖h3ToH1‖ ≤ 1 :=
  h3ToH1.opNorm_le_bound zero_le_one fun V => (norm_h3ToH1_le V).trans_eq (one_mul ‖V‖).symm

theorem norm_h3ToL2 : ‖h3ToL2‖ ≤ 1 :=
  h3ToL2.opNorm_le_bound zero_le_one fun V => (norm_h3ToL2_le V).trans_eq (one_mul ‖V‖).symm

theorem norm_h3D1ToH2 : ‖h3D1ToH2‖ ≤ physicalFrequencyScale :=
  h3D1ToH2.opNorm_le_bound physicalFrequencyScale_pos.le norm_h3D1ToH2_le

end KS
