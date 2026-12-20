import KS.Stability.FiniteIntervals.HLUpwardEnvelope
import KS.Stability.FiniteIntervals.HLMonotoneProfileCharge
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Only upward excursions of U, measured on the cell itself, cost
energy. An arbitrarily large descending component is removed exactly. -/
theorem finite_HL_upward_clamped (U Y : ℝ→ℝ) {a z b : ℝ} (az : a≤z)
    (u : ContDiff ℝ 1 U) (y : ContDiff ℝ 1 Y)
    (ac : AbsolutelyContinuousOnInterval (deriv Y) a z)
    (dd : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (i₂ : Integrable (fun x=>(deriv (deriv Y) x)^2))
    (yl : Y a=0) (yr : Y z=0) (outside : ∀ x,x∉Icc a z → Y x=0)
    (rise : ∀ x∈Icc a z,∀ w∈Icc a z,x≤w → U w-U x≤2*b^3) :
    (∫ x,deriv U x*(Y x)^2)/2≤(∫ x,(deriv (deriv Y) x)^2)/8+b^4*(∫ x,(Y x)^2) := by
  obtain ⟨C,c⟩:=(isCompact_Icc (a:=a) (b:=z)).exists_bound_of_continuousOn u.continuous_deriv_one.continuousOn
  let K : NNReal:=⟨max C 0,le_max_right ..⟩
  have lip : LipschitzOnWith K U (Icc a z):=(convex_Icc a z).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t _=>(u.differentiable (by decide)) t) (fun t ht=>by
      change ‖deriv U t‖≤max C 0
      exact (c t ht).trans (le_max_left ..))
  obtain ⟨S,anti,lipschitz,near⟩:=finite_HL_upward_envelope U az u.continuous.continuousOn lip rise
  have H:=finite_HL_monotone_profile_charge U S Y az u lipschitz y ac dd i₂.intervalIntegrable yl yr
    (fun x hx=>by linarith only [near x hx]) (fun x _=>anti.deriv_nonpos (x:=x))
  have vanish (x : ℝ) (hx : x∉Ioc a z) : Y x=0 := by
    by_cases h : x∈Icc a z
    · have eq : x=a := le_antisymm (le_of_not_gt (fun gt=>hx ⟨gt,h.2⟩)) h.1
      rwa [eq]
    · exact outside x h
  have M : (∫ x in a..z,(Y x)^2)=∫ x,(Y x)^2 := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    by_contra h
    exact hx (by simp [vanish x h])
  have P : (∫ x in a..z,deriv U x*(Y x)^2)=∫ x,deriv U x*(Y x)^2 := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    by_contra h
    exact hx (by simp [vanish x h])
  have C' : (∫ x in a..z,(deriv (deriv Y) x)^2)≤∫ x,(deriv (deriv Y) x)^2 := by
    rw [intervalIntegral.integral_of_le az]
    exact setIntegral_le_integral i₂ (Eventually.of_forall fun _=>sq_nonneg _)
  rw [P,M] at H
  linarith only [H,C']
end KS.Stability