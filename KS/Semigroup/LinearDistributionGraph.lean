module

public import KS.Foundations.SchwartzTesting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The distributional linear graph and its L² energy bound -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter LineDeriv
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace KS

/-- The unweighted KS linear expression on actual tempered distributions. -/
def distributionLinear (V : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  -(∂_{(1 : ℝ)} (∂_{(1 : ℝ)} V)) -
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} V)))

theorem distributionLinear_apply (V : 𝓢'(ℝ, ℂ)) (ψ : Schwartz) :
    distributionLinear V ψ = V (schwartzLinear 0 ψ) := by
  change -((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} V)) ψ) -
    (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} V)))) ψ = _
  simp only [distribution_lineDerivOne_apply, neg_neg, schwartzLinear, Complex.ofReal_zero,
    neg_zero, zero_smul, zero_sub, map_sub, map_neg, schwartzDerivative]

theorem distributionLinear_eq_iff_schwartzTest (f g : L2) :
    distributionLinear (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) ↔
      ∀ ψ : Schwartz, schwartzTestL2 ψ g = schwartzTestL2 (schwartzLinear 0 ψ) f := by
  constructor
  · intro hG ψ
    simp only [schwartzTestL2_apply_distribution, ← hG, distributionLinear_apply]
  · intro h
    ext ψ
    rw [distributionLinear_apply]
    exact (h ψ).symm

theorem coeFn_fourierL2_of_distributionLinear (f g : L2)
    (hG : distributionLinear (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) :
    (fourierL2 g : ℝ → ℂ) =ᵐ[volume]
      fun ω => -(linearSymbol 0 (2 * Real.pi * ω) : ℂ) * fourierL2 f ω := by
  have htest := (distributionLinear_eq_iff_schwartzTest f g).mp hG
  let symbol := fun ω : ℝ => -(linearSymbol 0 (2 * Real.pi * ω) : ℂ)
  have hsymbol : Continuous symbol := by
    unfold symbol linearSymbol
    fun_prop
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourierL2 g)).locallyIntegrable one_le_two)
    ((Lp.memLp (fourierL2 f)).locallyIntegrable one_le_two |>.continuous_mul hsymbol)
  intro ρ hρ hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ ρ) := hc.comp_left rfl
  have hρ' : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ ρ) := by fun_prop
  let χ : Schwartz := hc'.toSchwartzMap hρ'
  let θ : Schwartz := 𝓕⁻ (schwartzLinear 0 (𝓕 χ))
  have hθ (ω : ℝ) : θ ω = symbol ω * χ ω := by
    simpa only [θ, symbol, fourierInv_fourier_eq] using fourierInv_schwartzLinear 0 (𝓕 χ) ω
  have hpair : (∫ ω : ℝ, χ ω * fourierL2 g ω) = ∫ ω : ℝ, θ ω * fourierL2 f ω := by
    calc
      _ = schwartzTestL2 (𝓕 χ) g := by rw [integral_schwartz_mul_fourierL2, schwartzTestL2_apply]
      _ = schwartzTestL2 (schwartzLinear 0 (𝓕 χ)) f := htest (𝓕 χ)
      _ = _ := by
        rw [schwartzTestL2_apply]
        simpa only [θ, fourier_fourierInv_eq] using (integral_schwartz_mul_fourierL2 f θ).symm
  have hgχ := integrable_schwartz_mul_L2 χ (fourierL2 g)
  have hfθ := integrable_schwartz_mul_L2 θ (fourierL2 f)
  have hmul (ω : ℝ) :
      θ ω * fourierL2 f ω = χ ω * (symbol ω * fourierL2 f ω) := by
    rw [hθ, mul_comm (symbol ω) (χ ω), mul_assoc]
  have hfχ := hfθ.congr (Eventually.of_forall hmul)
  change (∫ ω : ℝ, χ ω * fourierL2 g ω) = ∫ ω : ℝ, χ ω * (symbol ω * fourierL2 f ω)
  apply sub_eq_zero.mp
  rw [← integral_sub hgχ hfχ]
  calc
    _ = ∫ ω : ℝ, χ ω * fourierL2 g ω - θ ω * fourierL2 f ω :=
      integral_congr_ae (Eventually.of_forall fun ω =>
        congrArg (fun z : ℂ => χ ω * fourierL2 g ω - z) (hmul ω).symm)
    _ = 0 := by rw [integral_sub hgχ hfθ, hpair, sub_self]

theorem re_inner_le_of_distributionLinear (f g : L2)
    (hG : distributionLinear (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) :
    (⟪f, g⟫_ℂ).re ≤ (1 / 4 : ℝ) * ‖f‖ ^ 2 := by
  let F := fourierL2 f
  let G := fourierL2 g
  let p := fun ω : ℝ => linearSymbol 0 (2 * Real.pi * ω)
  have hinner := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) F G
  have hweight : (fun ω : ℝ => (⟪F ω, G ω⟫_ℂ).re) =ᵐ[volume]
      fun ω => -p ω * ‖F ω‖ ^ 2 := by
    filter_upwards [coeFn_fourierL2_of_distributionLinear f g hG] with ω hω
    change G ω = -(p ω : ℂ) * F ω at hω
    simp only [RCLike.inner_apply', hω]
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hweightedIntegrable := hinner.re.congr hweight
  have hboundIntegrable : Integrable (fun ω : ℝ => (1 / 4 : ℝ) * ‖F ω‖ ^ 2) volume := by
    exact ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) F F).re.const_mul (1 / 4 : ℝ)).congr
      (Eventually.of_forall fun ω =>
        congrArg (fun x : ℝ => (1 / 4 : ℝ) * x) (inner_self_eq_norm_sq (𝕜 := ℂ) (F ω)))
  calc
    (⟪f, g⟫_ℂ).re = ∫ ω : ℝ, (⟪F ω, G ω⟫_ℂ).re := by
      rw [← fourierL2.inner_map_map f g, MeasureTheory.L2.inner_def]
      exact (integral_re hinner).symm
    _ = ∫ ω : ℝ, -p ω * ‖F ω‖ ^ 2 := integral_congr_ae hweight
    _ ≤ ∫ ω : ℝ, (1 / 4 : ℝ) * ‖F ω‖ ^ 2 := by
      apply integral_mono_ae hweightedIntegrable hboundIntegrable
      refine Eventually.of_forall fun ω => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hp := linearSymbol_lower_bound 0 (2 * Real.pi * ω)
      change (0 : ℝ) - 1 / 4 ≤ p ω at hp
      linarith only [hp]
    _ = _ := by rw [integral_const_mul, ← l2_norm_sq_eq_integral, show ‖F‖ = ‖f‖ from fourierL2.norm_map f]

end KS
