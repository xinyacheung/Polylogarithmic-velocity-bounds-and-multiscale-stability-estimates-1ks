import KS.Stability.PhysicalSpace.LinearizedHeightWeakJet
import KS.Stability.Estimates.GapRectangleFields

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The spatial weak form is actually integrable on a bounded interval.
Rewriting its square terms by the weak-jet polynomial only uses the
first weight slope's Lipschitz bound. -/
theorem linearizedHeight_spatial_form_intervalIntegrable
    (b W : ℝ → ℝ) {B : ℝ≥0}
    (hb : Differentiable ℝ b) (hA : LipschitzWith B (deriv b))
    (hW : ContDiff ℝ 2 W) (l r : ℝ) (_hlr : l ≤ r) :
    let A := deriv b
    let Y := fun x => Real.exp (-b x) * W x
    IntervalIntegrable (fun x =>
      -((deriv (deriv Y) x + A x^2 * Y x)^2) +
        (2*A x*deriv Y x + deriv A x * Y x)^2 + deriv Y x^2 -
        (A x * Y x)^2) volume l r := by
  dsimp only
  let A := deriv b
  let Y := fun x => Real.exp (-b x) * W x
  let G := fun x => linearizedHeightWeakJetDensity (b x) (A x) (deriv A x) 0
    (W x) (deriv W x) (deriv (deriv W) x)
  have he : ∀ᵐ x : ℝ, -((deriv (deriv Y) x + A x^2 * Y x)^2) +
        (2*A x*deriv Y x + deriv A x * Y x)^2 + deriv Y x^2 -
        (A x * Y x)^2 = G x := by
    filter_upwards [linearizedHeight_conjugation_to_jet_ae b W (fun _ => 0) hb hA hW] with x hx
    simpa only [zero_mul,add_zero] using hx
  have hW₁ : ContDiff ℝ 1 (deriv W) := hW.deriv'
  have hc₂ : Continuous (deriv (deriv W)) := hW₁.continuous_deriv_one
  have hc₁ : Continuous (deriv W) := hW₁.continuous
  let H := fun x => Real.exp (-2*b x) *
    (-((deriv (deriv W) x)^2) + 4*A x*deriv (deriv W) x*deriv W x -
      4*A x^2*deriv (deriv W) x*W x + (deriv W x)^2 - 2*A x*deriv W x*W x)
  let J := fun x => Real.exp (-2*b x) * (2*deriv (deriv W) x*W x)
  have hbc : Continuous b := hb.continuous
  have hAc : Continuous A := hA.continuous
  have hWc : Continuous W := hW.continuous
  have hH : Continuous H := by unfold H; fun_prop
  have hJ : Continuous J := by unfold J; fun_prop
  have hI : IntervalIntegrable (deriv A) volume l r :=
    hA.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv
  have hD : IntervalIntegrable G volume l r := by
    have hg : G = fun x => H x + deriv A x * J x := by
      funext x
      dsimp only [G,H,J,linearizedHeightWeakJetDensity]
      ring
    rw [hg]
    exact (hH.intervalIntegrable _ _).add (hI.mul_continuousOn hJ.continuousOn)
  exact hD.congr_ae (ae_restrict_of_ae (he.mono fun _ hx => hx.symm))


end KS.Stability
