module

public import KS.Foundations.H2Characterization
public import KS.Foundations.H2ProductData
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-! # A dense Schwartz core and the weak Leibniz rules in H² -/

@[expose] public section
noncomputable section
open MeasureTheory Filter SchwartzMap LineDeriv
open scoped ENNReal

namespace KS

def h2SchwartzCore (φ : Schwartz) : H2 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm (φ.toLp 2 volume)

theorem denseRange_h2SchwartzCore : DenseRange h2SchwartzCore :=
  (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.surjective.denseRange.comp
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ 2 2).symm.continuous

def h2SchwartzCoreFunction (φ : Schwartz) : Schwartz :=
  SchwartzMap.fourierMultiplierCLM ℂ h2Rho φ

theorem h2ToL2_h2SchwartzCore (φ : Schwartz) :
    h2ToL2 (h2SchwartzCore φ) = (h2SchwartzCoreFunction φ).toLp 2 volume := by
  apply l2_toDistribution_injective
  change (h2ToL2 (h2SchwartzCore φ) : 𝓢'(ℝ, ℂ)) =
    ((h2SchwartzCoreFunction φ).toLp 2 volume : 𝓢'(ℝ, ℂ))
  rw [h2ToL2_toDistribution]
  rw [h2SchwartzCore, BesselPotentialSpace.toLpₗᵢ_symm_apply, besselPotential_neg_two_eq,
    Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
  exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hasTemperateGrowth_h2Rho φ

theorem distribution_derivative_schwartz_toLp (φ : Schwartz) :
    ∂_{(1 : ℝ)} (φ.toLp 2 volume : 𝓢'(ℝ, ℂ)) =
      ((∂_{(1 : ℝ)} φ : Schwartz).toLp 2 volume : 𝓢'(ℝ, ℂ)) := by
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
  exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq φ 1

theorem h2D1_h2SchwartzCore (φ : Schwartz) :
    h2D1 (h2SchwartzCore φ) = (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ) : Schwartz).toLp 2 volume := by
  apply l2_toDistribution_injective
  change (h2D1 (h2SchwartzCore φ) : 𝓢'(ℝ, ℂ)) =
    ((∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ) : Schwartz).toLp 2 volume : 𝓢'(ℝ, ℂ))
  rw [h2D1_toDistribution, h2ToL2_h2SchwartzCore, distribution_derivative_schwartz_toLp]

theorem h2D2_h2SchwartzCore (φ : Schwartz) :
    h2D2 (h2SchwartzCore φ) =
      (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ)) : Schwartz).toLp 2 volume := by
  apply l2_toDistribution_injective
  change (h2D2 (h2SchwartzCore φ) : 𝓢'(ℝ, ℂ)) =
    ((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ)) : Schwartz).toLp 2 volume : 𝓢'(ℝ, ℂ))
  rw [h2D2_toDistribution_D1, h2D1_h2SchwartzCore, distribution_derivative_schwartz_toLp]

theorem h2Representative0_h2SchwartzCore (φ : Schwartz) :
    (h2Representative0 (h2SchwartzCore φ) : ℝ → ℂ) = h2SchwartzCoreFunction φ :=
  ((h2Representative0 (h2SchwartzCore φ)).continuous.ae_eq_iff_eq volume
    (h2SchwartzCoreFunction φ).continuous).mp
      ((h2Representative0_ae (h2SchwartzCore φ)).trans (by
        rw [h2ToL2_h2SchwartzCore]
        exact (h2SchwartzCoreFunction φ).coeFn_toLp 2 volume))

theorem h2Representative1_h2SchwartzCore (φ : Schwartz) :
    (h2Representative1 (h2SchwartzCore φ) : ℝ → ℂ) =
      (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ) : Schwartz) :=
  ((h2Representative1 (h2SchwartzCore φ)).continuous.ae_eq_iff_eq volume
    (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ) : Schwartz).continuous).mp
      ((h2Representative1_ae (h2SchwartzCore φ)).trans (by
        rw [h2D1_h2SchwartzCore]
        exact (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ) : Schwartz).coeFn_toLp 2 volume))

def schwartzProduct (φ ψ : Schwartz) : Schwartz :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ

theorem schwartzProduct_apply (φ ψ : Schwartz) (x : ℝ) :
    schwartzProduct φ ψ x = φ x * ψ x :=
  SchwartzMap.pairing_apply_apply (ContinuousLinearMap.mul ℂ ℂ) φ ψ x

theorem schwartzProduct_lineDeriv (φ ψ : Schwartz) :
    ∂_{(1 : ℝ)} (schwartzProduct φ ψ) =
      schwartzProduct (∂_{(1 : ℝ)} φ) ψ + schwartzProduct φ (∂_{(1 : ℝ)} ψ) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv,
    add_apply, schwartzProduct_apply]
  exact (φ.differentiableAt.hasDerivAt.mul ψ.differentiableAt.hasDerivAt).deriv

theorem schwartzProduct_secondLineDeriv (φ ψ : Schwartz) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (schwartzProduct φ ψ)) =
      schwartzProduct (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} φ)) ψ +
      (2 : ℂ) • schwartzProduct (∂_{(1 : ℝ)} φ) (∂_{(1 : ℝ)} ψ) +
      schwartzProduct φ (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) := by
  rw [schwartzProduct_lineDeriv φ ψ, lineDerivOp_add, schwartzProduct_lineDeriv,
    schwartzProduct_lineDeriv]
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem h2Product0_h2SchwartzCore (φ ψ : Schwartz) :
    h2Product0 (h2SchwartzCore φ) (h2SchwartzCore ψ) =
      (schwartzProduct (h2SchwartzCoreFunction φ) (h2SchwartzCoreFunction ψ)).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [coeFn_h2Product0 (h2SchwartzCore φ) (h2SchwartzCore ψ),
    (h2SchwartzCoreFunction φ).coeFn_toLp 2 volume, (h2SchwartzCoreFunction ψ).coeFn_toLp 2 volume,
    (schwartzProduct (h2SchwartzCoreFunction φ) (h2SchwartzCoreFunction ψ)).coeFn_toLp 2 volume]
    with x h hφ hψ hprod
  simp only [h, h2ToL2_h2SchwartzCore, hφ, hψ, hprod, schwartzProduct_apply]

theorem h2Product1_h2SchwartzCore (φ ψ : Schwartz) :
    h2Product1 (h2SchwartzCore φ) (h2SchwartzCore ψ) =
      (∂_{(1 : ℝ)} (schwartzProduct (h2SchwartzCoreFunction φ) (h2SchwartzCoreFunction ψ))
        : Schwartz).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [coeFn_h2Product1 (h2SchwartzCore φ) (h2SchwartzCore ψ),
    (h2SchwartzCoreFunction φ).coeFn_toLp 2 volume, (h2SchwartzCoreFunction ψ).coeFn_toLp 2 volume,
    (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ) : Schwartz).coeFn_toLp 2 volume,
    (∂_{(1 : ℝ)} (h2SchwartzCoreFunction ψ) : Schwartz).coeFn_toLp 2 volume,
    (∂_{(1 : ℝ)} (schwartzProduct (h2SchwartzCoreFunction φ) (h2SchwartzCoreFunction ψ))
      : Schwartz).coeFn_toLp 2 volume] with x h hφ hψ hφ' hψ' hprod
  rw [h, hprod]
  simp only [h2D1_h2SchwartzCore, h2ToL2_h2SchwartzCore, hφ, hψ, hφ', hψ',
    schwartzProduct_lineDeriv, add_apply, schwartzProduct_apply]

theorem h2Product2_h2SchwartzCore (φ ψ : Schwartz) :
    h2Product2 (h2SchwartzCore φ) (h2SchwartzCore ψ) =
      (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (schwartzProduct (h2SchwartzCoreFunction φ) (h2SchwartzCoreFunction ψ)))
        : Schwartz).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [coeFn_h2Product2 (h2SchwartzCore φ) (h2SchwartzCore ψ),
    (h2SchwartzCoreFunction φ).coeFn_toLp 2 volume, (h2SchwartzCoreFunction ψ).coeFn_toLp 2 volume,
    (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ) : Schwartz).coeFn_toLp 2 volume,
    (∂_{(1 : ℝ)} (h2SchwartzCoreFunction ψ) : Schwartz).coeFn_toLp 2 volume,
    (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (h2SchwartzCoreFunction φ)) : Schwartz).coeFn_toLp 2 volume,
    (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (h2SchwartzCoreFunction ψ)) : Schwartz).coeFn_toLp 2 volume,
    (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (schwartzProduct (h2SchwartzCoreFunction φ) (h2SchwartzCoreFunction ψ)))
      : Schwartz).coeFn_toLp 2 volume] with x h hφ hψ hφ' hψ' hφ'' hψ'' hprod
  rw [h, hprod]
  simp only [h2D2_h2SchwartzCore, h2D1_h2SchwartzCore, h2ToL2_h2SchwartzCore,
    hφ, hψ, hφ', hψ', hφ'', hψ'', schwartzProduct_secondLineDeriv,
    add_apply, smul_apply, smul_eq_mul, schwartzProduct_apply, mul_assoc]

theorem h2Product_distribution_derivative (U V : H2) :
    ∂_{(1 : ℝ)} (h2Product0 U V : 𝓢'(ℝ, ℂ)) = (h2Product1 U V : 𝓢'(ℝ, ℂ)) :=
  denseRange_h2SchwartzCore.induction_on₂
    (p := fun U V => ∂_{(1 : ℝ)} (h2Product0 U V : 𝓢'(ℝ, ℂ)) = (h2Product1 U V : 𝓢'(ℝ, ℂ)))
    (isClosed_eq
      ((lineDerivOpCLM ℂ 𝓢'(ℝ, ℂ) (1 : ℝ)).continuous.comp
        ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp
          ((h2Product0.continuous.comp continuous_fst).clm_apply continuous_snd)))
      ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp
        ((h2Product1.continuous.comp continuous_fst).clm_apply continuous_snd)))
    (fun φ ψ => by rw [h2Product0_h2SchwartzCore, h2Product1_h2SchwartzCore,
      distribution_derivative_schwartz_toLp]) U V

theorem h2Product1_distribution_derivative (U V : H2) :
    ∂_{(1 : ℝ)} (h2Product1 U V : 𝓢'(ℝ, ℂ)) = (h2Product2 U V : 𝓢'(ℝ, ℂ)) :=
  denseRange_h2SchwartzCore.induction_on₂
    (p := fun U V => ∂_{(1 : ℝ)} (h2Product1 U V : 𝓢'(ℝ, ℂ)) = (h2Product2 U V : 𝓢'(ℝ, ℂ)))
    (isClosed_eq
      ((lineDerivOpCLM ℂ 𝓢'(ℝ, ℂ) (1 : ℝ)).continuous.comp
        ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp
          ((h2Product1.continuous.comp continuous_fst).clm_apply continuous_snd)))
      ((Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp
        ((h2Product2.continuous.comp continuous_fst).clm_apply continuous_snd)))
    (fun φ ψ => by rw [h2Product1_h2SchwartzCore, h2Product2_h2SchwartzCore,
      distribution_derivative_schwartz_toLp]) U V

theorem h2Product_distribution_secondDerivative (U V : H2) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (h2Product0 U V : 𝓢'(ℝ, ℂ))) = (h2Product2 U V : 𝓢'(ℝ, ℂ)) := by
  rw [h2Product_distribution_derivative, h2Product1_distribution_derivative]

end KS
