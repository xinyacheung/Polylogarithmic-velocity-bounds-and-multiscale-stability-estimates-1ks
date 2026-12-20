import KS.Stability.PhysicalSpace.ConjugationForm

open Set Filter MeasureTheory
open scoped ContDiff NNReal

namespace KS.Stability

/-- Write the exact conjugated form in the unconjugated jet. This form
only uses the lower-order weight coefficients, and is suitable for
passing to the full line before removing the smoothing. -/
noncomputable def linearizedHeightWeakJetDensity
    (b A A₁ m w w₁ w₂ : ℝ) : ℝ :=
  Real.exp (-2*b) *
    (-w₂^2 + 4*A*w₂*w₁ + (2*A₁-4*A^2)*w₂*w + w₁^2 - 2*A*w₁*w + m*w^2)

theorem linearizedHeight_conjugation_to_jet_ae (b W m : ℝ → ℝ) {B : ℝ≥0}
    (hb : Differentiable ℝ b) (hA : LipschitzWith B (deriv b))
    (hW : ContDiff ℝ 2 W) :
    let A := deriv b
    let Y := fun x => Real.exp (-b x) * W x
    ∀ᵐ x : ℝ,
      -((deriv (deriv Y) x + A x^2 * Y x)^2) +
        (2*A x*deriv Y x + deriv A x * Y x)^2 + deriv Y x^2 -
        (A x * Y x)^2 + m x * (Y x)^2 =
        linearizedHeightWeakJetDensity (b x) (A x) (deriv A x) (m x)
          (W x) (deriv W x) (deriv (deriv W) x) := by
  dsimp only
  have hD := hW.differentiable (by decide)
  have hD₂ : Differentiable ℝ (deriv W) :=
    ((show ContDiff ℝ ((1 : ℕ∞ω) + 1) W from hW).deriv').differentiable (by decide)
  filter_upwards [hA.ae_differentiableAt_real] with x hx
  have h₁ := (derivative_exp_weight_mul (s := -1) (hb x).hasDerivAt (hD x).hasDerivAt).deriv
  have h₂ := (derivative2_exp_weight_mul (-1) x hb hD hx (hD₂ x)).deriv
  simp only [neg_one_mul, neg_sq, one_pow, one_mul] at h₁ h₂
  rw [h₂,h₁,linearizedHeightWeakJetDensity]
  have he : Real.exp (-2*b x) = (Real.exp (-b x))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- A measurable representative may replace the second derivative of the
weight inside each spatial density, using the genuine a.e. equality. -/
theorem linearizedHeight_conjugation_integral_with_slope_rep
    (b W m ν : ℝ → ℝ) {B : ℝ≥0}
    (hb : Differentiable ℝ b) (hA : LipschitzWith B (deriv b))
    (hW : ContDiff ℝ 2 W) (hν : deriv (deriv b) =ᵐ[volume] ν)
    (l r : ℝ) (hlr : l ≤ r) :
    let A := deriv b
    let Y := fun x => Real.exp (-b x) * W x
    (∫ x in l..r, -((deriv (deriv Y) x + A x^2 * Y x)^2) +
        (2*A x*deriv Y x + deriv A x * Y x)^2 + deriv Y x^2 -
        (A x * Y x)^2 + m x * (Y x)^2) =
      ∫ x in l..r, linearizedHeightWeakJetDensity (b x) (A x) (ν x) (m x)
        (W x) (deriv W x) (deriv (deriv W) x) := by
  dsimp only
  rw [intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hlr]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [linearizedHeight_conjugation_to_jet_ae b W m hb hA hW, hν] with x hx hx'
  simpa only [hx'] using hx


end KS.Stability
