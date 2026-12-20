module

public import KS.Foundations.H2Embedding
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The actual second weak derivative graph characterizes Bessel H² -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter LineDeriv
open scoped ENNReal NNReal

namespace KS

theorem l2_toDistribution_injective : Function.Injective (fun f : L2 => (f : 𝓢'(ℝ, ℂ))) :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

theorem distribution_lineDeriv_one (V : 𝓢'(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} V = (2 * (Real.pi : ℂ) * Complex.I) •
      TemperedDistribution.fourierMultiplierCLM ℂ Complex.ofReal V := by
  simpa using TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM (1 : ℝ) V

theorem distribution_secondDeriv_one (V : 𝓢'(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} V) = -(physicalFrequencyScale ^ 2) •
      TemperedDistribution.fourierMultiplierCLM ℂ (fun ω : ℝ => (ω : ℂ) ^ 2) V := by
  rw [distribution_lineDeriv_one, distribution_lineDeriv_one, map_smul, smul_smul,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      Complex.hasTemperateGrowth_ofReal Complex.hasTemperateGrowth_ofReal]
  have hk : (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) =
      (-(physicalFrequencyScale ^ 2) : ℝ) := by
    simp only [physicalFrequencyScale, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf
    simp only [Complex.I_sq, mul_neg_one, neg_mul]
  simp only [hk, Complex.coe_smul]
  exact congrArg (fun q : ℝ → ℂ => -(physicalFrequencyScale ^ 2) •
    TemperedDistribution.fourierMultiplierCLM ℂ q V)
    (funext (fun ω => (pow_two (ω : ℂ)).symm))

theorem distribution_fourierMultiplier_add (q r : ℝ → ℂ)
    (hq : q.HasTemperateGrowth) (hr : r.HasTemperateGrowth) (V : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (q + r) V =
      TemperedDistribution.fourierMultiplierCLM ℂ q V +
        TemperedDistribution.fourierMultiplierCLM ℂ r V := by
  simp only [TemperedDistribution.fourierMultiplierCLM_apply,
    TemperedDistribution.smulLeftCLM_add hq hr, add_apply, FourierTransform.fourierInv_add]

theorem besselPotential_two_eq_add (V : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.besselPotential ℝ ℂ 2 V = V +
      TemperedDistribution.fourierMultiplierCLM ℂ (fun ω : ℝ => (ω : ℂ) ^ 2) V := by
  have hsymbol : (fun ω : ℝ => (((1 + ‖ω‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
      (fun _ : ℝ => (1 : ℂ)) + (fun ω : ℝ => (ω : ℂ) ^ 2) :=
    funext (fun ω => by norm_num [Real.norm_eq_abs, sq_abs])
  rw [TemperedDistribution.besselPotential, hsymbol,
    distribution_fourierMultiplier_add (fun _ : ℝ => 1) (fun ω : ℝ => (ω : ℂ) ^ 2)
      (by fun_prop) (by fun_prop), TemperedDistribution.fourierMultiplierCLM_const]
  simp only [one_smul, ContinuousLinearMap.id_apply]

theorem besselPotential_two_eq (V : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.besselPotential ℝ ℂ 2 V =
      V - (physicalFrequencyScale ^ 2)⁻¹ • ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} V) := by
  rw [besselPotential_two_eq_add, distribution_secondDeriv_one, smul_smul]
  simp only [mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 physicalFrequencyScale_pos.ne'),
    neg_smul, one_smul, sub_neg_eq_add]

def liftH2 (f g : L2) (h : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) = (g : 𝓢'(ℝ, ℂ))) : H2 where
  toDistr := f
  toLp := f - (physicalFrequencyScale ^ 2)⁻¹ • g
  bessel_toDistr_eq_toLp := by
    rw [besselPotential_two_eq, h]
    simp only [← Lp.toTemperedDistributionCLM_apply, map_sub,
      ContinuousLinearMap.map_smul_of_tower]

theorem liftH2_toDistr (f g : L2)
    (h : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) = (g : 𝓢'(ℝ, ℂ))) :
    (liftH2 f g h).toDistr = (f : 𝓢'(ℝ, ℂ)) := rfl

theorem liftH2_toLp (f g : L2)
    (h : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) = (g : 𝓢'(ℝ, ℂ))) :
    (liftH2 f g h).toLp = f - (physicalFrequencyScale ^ 2)⁻¹ • g := rfl

theorem h2ToL2_liftH2 (f g : L2)
    (h : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) = (g : 𝓢'(ℝ, ℂ))) :
    h2ToL2 (liftH2 f g h) = f :=
  l2_toDistribution_injective (h2ToL2_toDistribution (liftH2 f g h))

theorem h2D2_liftH2 (f g : L2)
    (h : ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) = (g : 𝓢'(ℝ, ℂ))) :
    h2D2 (liftH2 f g h) = g := by
  apply l2_toDistribution_injective
  simpa only [h2D2_toDistribution, h2ToL2_liftH2] using h

theorem h2_toLp_eq (U : H2) : U.toLp = h2ToL2 U - (physicalFrequencyScale ^ 2)⁻¹ • h2D2 U := by
  apply l2_toDistribution_injective
  have hdist : (U.toLp : 𝓢'(ℝ, ℂ)) = (h2ToL2 U : 𝓢'(ℝ, ℂ)) -
      (physicalFrequencyScale ^ 2)⁻¹ • (h2D2 U : 𝓢'(ℝ, ℂ)) := by
    simpa only [h2D2_toDistribution, h2ToL2_toDistribution] using!
      U.bessel_toDistr_eq_toLp.symm.trans (besselPotential_two_eq U.toDistr)
  simpa only [← Lp.toTemperedDistributionCLM_apply, map_sub,
    ContinuousLinearMap.map_smul_of_tower] using hdist

theorem h2_secondDerivative_graph_iff (f g : L2) :
    (∃ U : H2, h2ToL2 U = f ∧ h2D2 U = g) ↔
      ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) = (g : 𝓢'(ℝ, ℂ)) := by
  constructor
  · rintro ⟨U, rfl, rfl⟩
    exact (h2D2_toDistribution U).symm
  · exact fun h => ⟨liftH2 f g h, h2ToL2_liftH2 f g h, h2D2_liftH2 f g h⟩

theorem exists_h2ToL2_iff (f : L2) :
    (∃ U : H2, h2ToL2 U = f) ↔
      ∃ g : L2, ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))) = (g : 𝓢'(ℝ, ℂ)) :=
  ⟨fun ⟨U, hf⟩ => ⟨h2D2 U, (h2_secondDerivative_graph_iff f (h2D2 U)).mp ⟨U, hf, rfl⟩⟩,
    fun ⟨g, hg⟩ => ⟨liftH2 f g hg, h2ToL2_liftH2 f g hg⟩⟩

theorem liftH2_h2ToL2_h2D2 (U : H2) :
    liftH2 (h2ToL2 U) (h2D2 U) (h2D2_toDistribution U).symm = U :=
  h2ToL2_injective (h2ToL2_liftH2 _ _ _)

end KS
