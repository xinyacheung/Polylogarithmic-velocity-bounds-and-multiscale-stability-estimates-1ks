module

public import KS.Foundations.H2Characterization
public import KS.Fourier.InverseL1Fourier
import Mathlib.Tactic.Ring

/-! # Complex linear evaluation of L² against a fixed Schwartz test -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter LineDeriv
open scoped NNReal ENNReal

namespace KS

/-- Evaluation on a fixed test after the actual L² embedding in tempered distributions. -/
def schwartzTestL2 (φ : Schwartz) : L2 →L[ℂ] ℂ :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp
    (Lp.toTemperedDistributionCLM ℂ volume 2)

theorem schwartzTestL2_apply_distribution (φ : Schwartz) (f : L2) :
    schwartzTestL2 φ f = (f : 𝓢'(ℝ, ℂ)) φ :=
  rfl

theorem schwartzTestL2_apply (φ : Schwartz) (f : L2) :
    schwartzTestL2 φ f = ∫ x : ℝ, φ x * f x := by
  rw [schwartzTestL2_apply_distribution, Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul]

theorem l2_eq_of_schwartzTestL2_eq (f g : L2) (h : ∀ φ : Schwartz, schwartzTestL2 φ f = schwartzTestL2 φ g) :
    f = g := by
  apply l2_toDistribution_injective
  ext φ
  exact h φ

theorem fourierInv_schwartzLinear (η : ℝ) (φ : Schwartz) (ω : ℝ) :
    (𝓕⁻ (schwartzLinear η φ) : Schwartz) ω =
      -(linearSymbol η (2 * Real.pi * ω) : ℂ) * (𝓕⁻ φ : Schwartz) ω := by
  have heven : linearSymbol η (2 * Real.pi * -ω) = linearSymbol η (2 * Real.pi * ω) := by
    unfold linearSymbol
    ring
  change (𝓕 (schwartzLinear η φ) : Schwartz) (-ω) =
    -(linearSymbol η (2 * Real.pi * ω) : ℂ) * (𝓕 φ : Schwartz) (-ω)
  rw [fourier_schwartzLinear, heven]

theorem schwartzTestL2_evolution_fourier (η : ℝ) (t : ℝ≥0) (φ : Schwartz) (f : L2) :
    schwartzTestL2 φ (evolution η t f) = ∫ ω : ℝ,
      (𝓕⁻ φ : Schwartz) ω * (frequencyMultiplier η t ω * fourierL2 f ω) := by
  rw [schwartzTestL2_apply, evolution_apply, integral_schwartz_mul_fourierInvL2]
  apply integral_congr_ae
  filter_upwards [coeFn_multiplication η t (fourierL2 f)] with ω hω
  rw [hω]

theorem distribution_lineDerivOne_apply (V : 𝓢'(ℝ, ℂ)) (φ : Schwartz) :
    (∂_{(1 : ℝ)} V) φ = -V (SchwartzMap.derivCLM ℂ ℂ φ) := by
  have hφ : ∂_{(1 : ℝ)} φ = SchwartzMap.derivCLM ℂ ℂ φ := by
    ext x
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv,
      SchwartzMap.derivCLM_apply]
  rw [TemperedDistribution.lineDerivOp_apply_apply, hφ, map_neg]

/-- Even spatial distribution derivatives transfer to the fixed test with positive sign. -/
theorem schwartzTestL2_schwartzLinear (η : ℝ) (φ : Schwartz) (f f₂ f₄ : L2)
    (h₂ : (f₂ : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (f : 𝓢'(ℝ, ℂ))))
    (h₄ : (f₄ : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
      (f : 𝓢'(ℝ, ℂ)))))) :
    schwartzTestL2 (schwartzLinear η φ) f = schwartzTestL2 φ ((-η) • f - f₂ - f₄) := by
  have htest₂ : schwartzTestL2 φ f₂ = schwartzTestL2 (schwartzDerivative 2 φ) f := by
    simp only [schwartzTestL2_apply_distribution, h₂, distribution_lineDerivOne_apply, neg_neg,
      schwartzDerivative]
  have htest₄ : schwartzTestL2 φ f₄ = schwartzTestL2 (schwartzDerivative 4 φ) f := by
    simp only [schwartzTestL2_apply_distribution, h₄, distribution_lineDerivOne_apply, neg_neg,
      schwartzDerivative]
  calc
    schwartzTestL2 (schwartzLinear η φ) f = (-(η : ℂ)) * schwartzTestL2 φ f -
        schwartzTestL2 (schwartzDerivative 2 φ) f - schwartzTestL2 (schwartzDerivative 4 φ) f := by
      simp only [schwartzTestL2_apply_distribution, schwartzLinear, map_sub, map_smul, smul_eq_mul]
    _ = schwartzTestL2 φ ((-η) • f - f₂ - f₄) := by
      simp only [← htest₂, ← htest₄, map_sub, ContinuousLinearMap.map_smul_of_tower,
        Complex.real_smul, Complex.ofReal_neg]

end KS
