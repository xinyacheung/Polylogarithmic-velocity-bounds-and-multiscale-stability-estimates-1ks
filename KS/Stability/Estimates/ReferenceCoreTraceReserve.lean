import KS.Stability.Estimates.ReferenceCoreTraceResidual

open MeasureTheory Set

namespace KS.Stability

/-- A complete matched core keeps at least half the model's positive
two-derivative and free-trace reserves after the signed coefficient
error is included. This step uses the same test across the core. -/
theorem reference_core_trace_reserve (P e₀ e₁ e₂ : ℝ → ℝ) {l u ξ : ℝ}
    (hξ : ξ ∈ Icc l u) (hP : AbsolutelyContinuousOnInterval P l u)
    (hD : AbsolutelyContinuousOnInterval (deriv P) l u)
    (hQ : IntervalIntegrable (fun x => (deriv (deriv P) x)^2) volume l u)
    (he₀ : IntervalIntegrable e₀ volume l u) (he₁ : IntervalIntegrable e₁ volume l u)
    (he₂ : IntervalIntegrable (fun x => e₂ x*(deriv (deriv P) x)^2) volume l u)
    (δ₀ δ₁ δ₂ β₀ β₁ α base : ℝ)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (h₀ : (∫ x in l..u, |e₀ x|) ≤ δ₀) (h₁ : (∫ x in l..u, |e₁ x|) ≤ δ₁)
    (h₂ : ∀ x ∈ Icc l u, e₂ x ≤ δ₂)
    (hbase : base ≤ -α*(∫ x in l..u, (deriv (deriv P) x)^2)-β₀*(P ξ)^2-β₁*(deriv P ξ)^2)
    (hSpend₀ : 3*δ₀ ≤ β₀/2) (hSpend₁ : 6*δ₀*(u-l)^2+2*δ₁ ≤ β₁/2)
    (hSpend₂ : 6*δ₀*(u-l)^3+2*δ₁*(u-l)+δ₂ ≤ α/2) :
    base + (∫ x in l..u, e₀ x*(P x)^2+e₁ x*(deriv P x)^2) +
      (∫ x in l..u, e₂ x*(deriv (deriv P) x)^2) ≤
      -(α/2)*(∫ x in l..u, (deriv (deriv P) x)^2)
        -(β₀/2)*(P ξ)^2-(β₁/2)*(deriv P ξ)^2 := by
  let L := u-l
  let D := ∫ x in l..u, (deriv (deriv P) x)^2
  have hlu : l ≤ u := hξ.1.trans hξ.2
  have hD₀ : 0 ≤ D := intervalIntegral.integral_nonneg hlu fun x _ => sq_nonneg _
  have HE := (le_abs_self _).trans
    (reference_core_trace_residual P e₀ e₁ hξ hP hD hQ he₀ he₁ δ₀ δ₁ hδ₀ hδ₁ h₀ h₁)
  have HE₂ : (∫ x in l..u, e₂ x*(deriv (deriv P) x)^2) ≤ δ₂*D := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hlu he₂ (hQ.const_mul δ₂)
      (fun x hx => mul_le_mul_of_nonneg_right (h₂ x hx) (sq_nonneg _))
  nlinarith only [HE,HE₂,hbase,
    mul_le_mul_of_nonneg_right hSpend₀ (sq_nonneg (P ξ)),
    mul_le_mul_of_nonneg_right hSpend₁ (sq_nonneg (deriv P ξ)),
    mul_le_mul_of_nonneg_right hSpend₂ hD₀]



end KS.Stability
