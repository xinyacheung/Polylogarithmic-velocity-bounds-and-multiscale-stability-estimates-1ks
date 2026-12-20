import KS.Stability.Estimates.ConservativeConvolution
import KS.Stability.Estimates.CompactL2Translation
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionPDE

open MeasureTheory Set SchwartzMap LineDeriv
open scoped NNReal
namespace KS.Stability

/-- Differentiate the kernel once on a true H² time slice, and transfer that
derivative onto the same slope before letting the kernel radius vanish. -/
theorem slope_deriv_convolution (Z : H2) (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (x : ℝ) :
    deriv (conservative_convolution (h2ToL2 Z) ρ) x =
      (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (h2D1 Z)).re := by
  let ψ := centeredLinearizedHeightKernel ρ x
  have hw := congrArg (fun D : 𝓢'(ℝ, ℂ) => D ψ) (h2D1_toDistribution Z)
  change schwartzTestL2 ψ (h2D1 Z) = (∂_{(1 : ℝ)} (h2ToL2 Z : 𝓢'(ℝ, ℂ))) ψ at hw
  rw [distribution_lineDerivOne_apply] at hw
  change schwartzTestL2 ψ (h2D1 Z) = -schwartzTestL2 (SchwartzMap.derivCLM ℂ ℂ ψ) (h2ToL2 Z) at hw
  change _ = (schwartzTestL2 ψ (h2D1 Z)).re
  rw [hw,schwartzTestL2_apply,← iteratedDeriv_one (f := conservative_convolution (h2ToL2 Z) ρ),
    conservative_convolution_jet _ ((Lp.memLp _).locallyIntegrable (by norm_num)) ρ hc 1 x]
  have eq (y : ℝ) : (SchwartzMap.derivCLM ℂ ℂ ψ) y*(h2ToL2 Z) y =
      -((h2ToL2 Z) y*(schwartzDerivative 1 ρ) (x-y)) := by
    rw [SchwartzMap.derivCLM_apply,show (ψ : ℝ → ℂ) = fun v => ρ (x-v) from funext (centeredLinearizedHeightKernel_apply ρ x)]
    change deriv (fun v => ρ (x-v)) y*(h2ToL2 Z) y = -((h2ToL2 Z) y*deriv (ρ : ℝ → ℂ) (x-y))
    rw [deriv_comp_const_sub]
    ring
  simp_rw [eq]
  rw [integral_neg,neg_neg]

/-- Uniform local-in-time L² approximation of the derivative along an H² lift.
The tolerance precedes all admissible real normalized mollifiers and times. -/
theorem slope_deriv_compact_approx {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (Z : C(ι,H2)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ρ : Schwartz) (ε : ℝ), ε < δ → HasCompactSupport (ρ : ℝ → ℂ) →
      (∀ r, 0 ≤ (ρ r).re) → (∀ r, (ρ r).im = 0) → (∫ r, (ρ r).re) = 1 →
      (∀ r, ε < |r| → (ρ r).re = 0) → ∀ t,
      let D := fun x => deriv (conservative_convolution (h2ToL2 (Z t)) ρ) x - ((h2D1 (Z t)) x).re
      Integrable (fun x => (D x)^2) volume ∧ (∫ x, (D x)^2) ≤ η^2 := by
  let F : C(ι,L2) := ⟨fun t => h2D1 (Z t),h2D1.continuous.comp Z.continuous⟩
  obtain ⟨δ,hδ,H⟩ := compact_centered_tests F hη
  refine ⟨δ,hδ,?_⟩
  intro ρ ε hε hc hp hr hm hs t
  dsimp only
  simp_rw [slope_deriv_convolution _ ρ hc]
  exact H ρ ε hε hp hr hm hs t

end KS.Stability
