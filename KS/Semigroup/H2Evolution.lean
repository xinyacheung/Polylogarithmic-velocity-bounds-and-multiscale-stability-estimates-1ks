module

public import KS.Foundations.H2RealScalars
public import KS.Foundations.H2PhysicalNorm

/-! # Strongly continuous evolution on the actual Bessel H² space -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal

namespace KS

theorem coeFn_fourierL2_evolution (η : ℝ) (t : ℝ≥0) (f : L2) :
    fourierL2 (evolution η t f) =ᵐ[volume] fun ω =>
      frequencyMultiplier η t ω * fourierL2 f ω :=
  coeFn_fourierL2_boundedFourierMultiplier (frequencyMultiplier η t)
    (frequencyMultiplier_memLp_top η t) f

theorem boundedFourierMultiplier_evolution_apply (q : ℝ → ℂ)
    (hq : MemLp q ∞ (volume : Measure ℝ)) (η : ℝ) (t : ℝ≥0) (f : L2) :
    boundedFourierMultiplier q hq (evolution η t f) =
      evolution η t (boundedFourierMultiplier q hq f) :=
  fourierL2.injective (Lp.ext (by
    filter_upwards [coeFn_fourierL2_boundedFourierMultiplier q hq (evolution η t f),
      coeFn_fourierL2_evolution η t f,
      coeFn_fourierL2_evolution η t (boundedFourierMultiplier q hq f),
      coeFn_fourierL2_boundedFourierMultiplier q hq f] with ω hq₁ hm₁ hm₂ hq₂
    simp only [hq₁, hm₁, hm₂, hq₂, mul_left_comm]))

def evolutionH2 (η : ℝ) (t : ℝ≥0) : H2 →L[ℂ] H2 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.toLinearIsometry.toContinuousLinearMap ∘L
    evolution η t ∘L (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).toLinearIsometry.toContinuousLinearMap

theorem evolutionH2_apply (η : ℝ) (t : ℝ≥0) (U : H2) :
    evolutionH2 η t U = (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm (evolution η t U.toLp) := by
  simp only [evolutionH2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply]

theorem evolutionH2_toLp (η : ℝ) (t : ℝ≥0) (U : H2) :
    (evolutionH2 η t U).toLp = evolution η t U.toLp := by
  rw [evolutionH2_apply, ← BesselPotentialSpace.toLpₗᵢ_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem h2ToL2_evolutionH2 (η : ℝ) (t : ℝ≥0) (U : H2) :
    h2ToL2 (evolutionH2 η t U) = evolution η t (h2ToL2 U) := by
  simpa only [h2ToL2_apply, evolutionH2_toLp] using
    boundedFourierMultiplier_evolution_apply h2Rho h2Rho_memLp_top η t U.toLp

theorem h2D1_evolutionH2 (η : ℝ) (t : ℝ≥0) (U : H2) :
    h2D1 (evolutionH2 η t U) = evolution η t (h2D1 U) := by
  simpa only [h2D1_apply, evolutionH2_toLp] using
    boundedFourierMultiplier_evolution_apply h2Q1 h2Q1_memLp_top η t U.toLp

theorem h2D2_evolutionH2 (η : ℝ) (t : ℝ≥0) (U : H2) :
    h2D2 (evolutionH2 η t U) = evolution η t (h2D2 U) := by
  simpa only [h2D2_apply, evolutionH2_toLp] using
    boundedFourierMultiplier_evolution_apply h2Q2 h2Q2_memLp_top η t U.toLp

theorem h2Jphys_evolutionH2 (η : ℝ) (t : ℝ≥0) (U : H2) :
    h2Jphys (evolutionH2 η t U) = evolution η t (h2Jphys U) := by
  simp only [h2Jphys_apply, h2ToL2_evolutionH2, h2D2_evolutionH2, map_sub]

theorem evolutionH2_zero_apply (η : ℝ) (U : H2) : evolutionH2 η 0 U = U :=
  BesselPotentialSpace.injective_toLp ℝ ℂ 2 2 (by
    simp only [evolutionH2_toLp, evolution_zero_apply])

theorem evolutionH2_zero (η : ℝ) : evolutionH2 η 0 = ContinuousLinearMap.id ℂ H2 :=
  ContinuousLinearMap.ext (evolutionH2_zero_apply η)

theorem evolutionH2_add_apply (η : ℝ) (s t : ℝ≥0) (U : H2) :
    evolutionH2 η (s + t) U = evolutionH2 η s (evolutionH2 η t U) :=
  BesselPotentialSpace.injective_toLp ℝ ℂ 2 2 (by
    simp only [evolutionH2_toLp, evolution_add_apply])

theorem evolutionH2_add (η : ℝ) (s t : ℝ≥0) :
    evolutionH2 η (s + t) = evolutionH2 η s ∘L evolutionH2 η t :=
  ContinuousLinearMap.ext (evolutionH2_add_apply η s t)

theorem continuous_evolutionH2 (η : ℝ) (U : H2) :
    Continuous (fun t : ℝ≥0 => evolutionH2 η t U) :=
  ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.continuous.comp
    (continuous_evolution η U.toLp)).congr (fun t => (evolutionH2_apply η t U).symm)

theorem h2N2_evolutionH2_le (η : ℝ) (t : ℝ≥0) (U : H2) :
    h2N2 (evolutionH2 η t U) ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) * h2N2 U := by
  simpa only [h2N2, h2Jphys_evolutionH2] using norm_evolution_apply_le η t (h2Jphys U)

end KS
