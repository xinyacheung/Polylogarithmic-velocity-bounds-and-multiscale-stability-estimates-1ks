import KS.Stability.Estimates.ReferenceCoreFreeTraces

open MeasureTheory Set

namespace KS.Stability

/-- Charge the matched-core coefficient error to the actual two free
traces and the local second derivative. The test is left intact at the
core edges. Only the displayed error, not the signed base form, is
estimated in absolute value. -/
theorem reference_core_trace_residual (P e₀ e₁ : ℝ → ℝ) {l u ξ : ℝ}
    (hξ : ξ ∈ Icc l u) (hP : AbsolutelyContinuousOnInterval P l u)
    (hD : AbsolutelyContinuousOnInterval (deriv P) l u)
    (hQ : IntervalIntegrable (fun x => (deriv (deriv P) x)^2) volume l u)
    (he₀ : IntervalIntegrable e₀ volume l u) (he₁ : IntervalIntegrable e₁ volume l u)
    (δ₀ δ₁ : ℝ) (_hδ₀ : 0 ≤ δ₀) (_hδ₁ : 0 ≤ δ₁)
    (h₀ : (∫ x in l..u, |e₀ x|) ≤ δ₀) (h₁ : (∫ x in l..u, |e₁ x|) ≤ δ₁) :
    let L := u-l
    let D := ∫ x in l..u, (deriv (deriv P) x)^2
    let T₀ := 3*(P ξ)^2+6*L^2*(deriv P ξ)^2+6*L^3*D
    let T₁ := 2*(deriv P ξ)^2+2*L*D
    |∫ x in l..u, e₀ x*(P x)^2+e₁ x*(deriv P x)^2| ≤ δ₀*T₀+δ₁*T₁ := by
  dsimp only
  let L := u-l
  let D := ∫ x in l..u, (deriv (deriv P) x)^2
  let T₀ := 3*(P ξ)^2+6*L^2*(deriv P ξ)^2+6*L^3*D
  let T₁ := 2*(deriv P ξ)^2+2*L*D
  have hlu : l ≤ u := hξ.1.trans hξ.2
  have hL : 0 ≤ L := sub_nonneg.mpr hlu
  have hD₀ : 0 ≤ D := intervalIntegral.integral_nonneg hlu fun x _ => sq_nonneg _
  have hT₀ : 0 ≤ T₀ := by dsimp only [T₀]; positivity
  have hT₁ : 0 ≤ T₁ := by dsimp only [T₁]; positivity
  have H := reference_core_free_trace P hξ hP hD hQ
  have heP : IntervalIntegrable (fun x => e₀ x*(P x)^2) volume l u :=
    he₀.mul_continuousOn (hP.continuousOn.pow 2)
  have heD : IntervalIntegrable (fun x => e₁ x*(deriv P x)^2) volume l u :=
    he₁.mul_continuousOn (hD.continuousOn.pow 2)
  have hmain := intervalIntegral.abs_integral_le_integral_abs
    (f := fun x => e₀ x*(P x)^2+e₁ x*(deriv P x)^2) (μ := volume) hlu
  have hp : (∫ x in l..u, |e₀ x*(P x)^2+e₁ x*(deriv P x)^2|) ≤
      ∫ x in l..u, T₀*|e₀ x|+T₁*|e₁ x| := by
    refine intervalIntegral.integral_mono_on hlu (heP.add heD).abs
      ((he₀.abs.const_mul T₀).add (he₁.abs.const_mul T₁)) ?_
    intro x hx
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (sq_nonneg (P x)),abs_of_nonneg (sq_nonneg (deriv P x))]
    calc
      _ ≤ |e₀ x| * T₀+|e₁ x| * T₁ := add_le_add
        (mul_le_mul_of_nonneg_left (H x hx).2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (H x hx).1 (abs_nonneg _))
      _ = _ := by ring
  rw [intervalIntegral.integral_add (he₀.abs.const_mul T₀) (he₁.abs.const_mul T₁),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hp
  exact hmain.trans (hp.trans ((add_le_add (mul_le_mul_of_nonneg_left h₀ hT₀)
    (mul_le_mul_of_nonneg_left h₁ hT₁)).trans_eq (by ring)))


end KS.Stability
