import KS.Stability.Estimates.ConservativeWeak
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedContinuity

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Convolution
namespace KS.Stability

/-- Scalar spatial regularization of either an L² conservative slope or
its L¹ mixed flux; convolution is in the receiving coordinate. -/
noncomputable def conservative_convolution (F : ℝ → ℂ) (ρ : Schwartz) (x : ℝ) :=
  ((F ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (ρ : ℝ → ℂ)) x).re

theorem conservative_convolution_jet (F : ℝ → ℂ) (hF : LocallyIntegrable F volume)
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (conservative_convolution F ρ) x =
      (∫ y : ℝ, F y * (schwartzDerivative n ρ) (x-y)).re := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  change iteratedDeriv n (fun v => ((F ⋆[L, volume] (ρ : ℝ → ℂ)) v).re) x = _
  rw [iteratedDeriv_real_part _ (hc.contDiff_convolution_right L hF (ρ.smooth ⊤)),
    iteratedDeriv_compact_convolution_right _ _ hF (ρ.smooth ⊤) hc, schwartzDerivative_coe]
  rfl

theorem L2_conservative_test (F : L2) (ρ : Schwartz) (x : ℝ) :
    (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) F).re =
      conservative_convolution F ρ x := by
  rw [schwartzTestL2_apply]
  apply congrArg Complex.re
  change _ = ∫ y, F y*ρ (x-y)
  simp_rw [centeredLinearizedHeightKernel_apply,mul_comm (ρ _)]

theorem L2_conservative_linear (F : L2) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (x : ℝ) :
    (schwartzTestL2 (schwartzLinear 0 (centeredLinearizedHeightKernel ρ x)) F).re =
      -iteratedDeriv 4 (conservative_convolution F ρ) x -
       iteratedDeriv 2 (conservative_convolution F ρ) x := by
  have loc := (Lp.memLp F).locallyIntegrable (by norm_num)
  rw [conservative_convolution_jet _ loc ρ hc 4 x,conservative_convolution_jet _ loc ρ hc 2 x,
    schwartzTestL2_apply]
  have hi (n : ℕ) : Integrable (fun y : ℝ => F y*(schwartzDerivative n ρ) (x-y)) := by
    simpa only [centeredLinearizedHeightKernel_apply,mul_comm (F _)] using
      integrable_schwartz_mul_L2 (centeredLinearizedHeightKernel (schwartzDerivative n ρ) x) F
  have eq (y : ℝ) : schwartzLinear 0 (centeredLinearizedHeightKernel ρ x) y*F y =
      -(F y*(schwartzDerivative 4 ρ) (x-y)) - F y*(schwartzDerivative 2 ρ) (x-y) := by
    rw [schwartzLinear_centeredLinearizedHeightKernel_apply,schwartzDerivative_coe,schwartzDerivative_coe]
    ring
  simp_rw [eq]
  rw [integral_sub (f := fun y => -(F y*(schwartzDerivative 4 ρ) (x-y))) (hi 4).neg (hi 2),integral_neg,Complex.sub_re,Complex.neg_re]

theorem L1_conservative_flux (F : L1) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (x : ℝ) :
    (schwartzTestL1 (SchwartzMap.derivCLM ℂ ℂ (centeredLinearizedHeightKernel ρ x)) F).re =
      -deriv (conservative_convolution F ρ) x := by
  have loc := (Lp.memLp F).locallyIntegrable (le_refl _)
  rw [← iteratedDeriv_one (f := conservative_convolution F ρ),
    conservative_convolution_jet _ loc ρ hc 1 x,schwartzTestL1_apply]
  have eq (y : ℝ) : (SchwartzMap.derivCLM ℂ ℂ (centeredLinearizedHeightKernel ρ x)) y*F y =
      -(F y*(schwartzDerivative 1 ρ) (x-y)) := by
    rw [SchwartzMap.derivCLM_apply,show (centeredLinearizedHeightKernel ρ x : ℝ → ℂ) = fun v => ρ (x-v) from funext (centeredLinearizedHeightKernel_apply ρ x)]
    change deriv (fun v => ρ (x-v)) y*F y = -(F y*deriv (ρ : ℝ → ℂ) (x-y))
    rw [deriv_comp_const_sub]
    ring
  simp_rw [eq]
  rw [integral_neg,Complex.neg_re]

end KS.Stability