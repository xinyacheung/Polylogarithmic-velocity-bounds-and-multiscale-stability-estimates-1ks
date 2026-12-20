import KS.Stability.Localization.BurgersMomentPrice
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Each bounded-test Burgers observable, including the signed entropy
flux, converges under spacetime fourth-error convergence on a finite box. -/
theorem local_burgers_observables_converge {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (u : ℕ → Z → ℝ) (w : Z → ℝ) (f : ℕ → Z → ℝ)
    (M : ℝ) (hM : 0≤M)
    (wi : Integrable (fun z => (w z)^4) μ) (fi : ∀ n,Integrable (f n) μ)
    (ei : ∀ n,Integrable (fun z => (u n z-w z)^4) μ)
    (err : Tendsto (fun n => ∫ z,(u n z-w z)^4 ∂μ) atTop (𝓝 0))
    (bound : ∀ n,∀ᵐ z ∂μ,|f n z|≤M*(|u n z-w z|+|(u n z)^2-(w z)^2|+|(u n z)^3-(w z)^3|)) :
    Tendsto (fun n => ∫ z,f n z ∂μ) atTop (𝓝 0) := by
  let A := (∫ z,1+(w z)^4 ∂μ)+1
  have IA : Integrable (fun z => 1+(w z)^4) μ := (integrable_const 1).add wi
  have ap : 0<A := by
    have H : 0≤∫ z,1+(w z)^4 ∂μ := integral_nonneg (fun z => by positivity)
    dsimp [A]; linarith
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  let δ := min 1 (ε/(24*(M+1)*A))
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have small := err.eventually_lt_const (pow_pos dp 4)
  have target : 12*M*δ*A<ε := by
    have D := (le_div_iff₀ (show 0<24*(M+1)*A by positivity)).mp (min_le_right 1 (ε/(24*(M+1)*A)))
    change δ*(24*(M+1)*A)≤ε at D
    nlinarith only [D,mul_pos dp ap,mul_nonneg hM (mul_nonneg dp.le ap.le)]
  filter_upwards [small] with n hn
  let b := fun z => 1+(w z)^4+δ⁻¹^4*(u n z-w z)^4
  have BI : Integrable b μ := IA.add ((ei n).const_mul _)
  have B : (∫ z,b z ∂μ)≤A := by
    dsimp only [b,A]
    rw [integral_add IA ((ei n).const_mul _),integral_const_mul]
    have H := mul_le_mul_of_nonneg_left hn.le (show 0≤δ⁻¹^4 by positivity)
    rw [←mul_pow,inv_mul_cancel₀ dp.ne',one_pow] at H; linarith
  have dom : ∀ᵐ z ∂μ,|f n z|≤(12*M*δ)*b z := (bound n).mono fun z hz => by
    have X := mul_le_mul_of_nonneg_left (local_burgers_moment_price (u n z) (w z) δ dp (min_le_left ..)) hM
    dsimp only [b]; rw [div_eq_mul_inv,mul_pow] at X
    exact hz.trans (X.trans_eq (by ring))
  have H := integral_mono_ae (fi n).abs (BI.const_mul _) dom
  rw [integral_const_mul] at H
  have N := norm_integral_le_integral_norm (f n) (μ:=μ)
  simp only [Real.norm_eq_abs] at N
  rw [Real.dist_eq,sub_zero]
  exact ((N.trans H).trans (mul_le_mul_of_nonneg_left B (by positivity))).trans_lt target
end KS.Stability

