import KS.Stability.Localization.ContactJetErrorPrice
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
theorem local_contact_jet_error_limit {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (w : Z → ℝ) (t x f : ℕ → Z → ℝ) (M : ℝ) (mp : 0≤M)
    (wi : Integrable (fun z => (w z)^4) μ) (fi : ∀ n,Integrable (f n) μ)
    (ti : ∀ n,Integrable (fun z => (t n z)^2) μ) (xi : ∀ n,Integrable (fun z => (x n z)^4) μ)
    (tc : Tendsto (fun n => ∫ z,(t n z)^2 ∂μ) atTop (𝓝 0))
    (xc : Tendsto (fun n => ∫ z,(x n z)^4 ∂μ) atTop (𝓝 0))
    (bound : ∀ n,∀ᵐ z ∂μ,|f n z|≤M*((1+(w z)^2)*|t n z|+(1+|w z|^3)*|x n z|)) :
    Tendsto (fun n => ∫ z,f n z ∂μ) atTop (𝓝 0) := by
  let A := (∫ z,1+(w z)^4 ∂μ)+2
  have IA : Integrable (fun z => 1+(w z)^4) μ := (integrable_const 1).add wi
  have ap : 0<A := by
    have H : 0≤∫ z,1+(w z)^4 ∂μ := integral_nonneg (fun _ => by positivity)
    dsimp [A]; linarith
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  let δ := ε/(8*(M+1)*A)
  have dp : 0<δ := by dsimp [δ]; positivity
  have target : 4*M*δ*A<ε := by
    have eq : δ*(8*(M+1)*A)=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [eq,mul_pos dp ap,mul_nonneg mp (mul_nonneg dp.le ap.le)]
  filter_upwards [tc.eventually_lt_const (pow_pos dp 2),xc.eventually_lt_const (pow_pos dp 4)] with n tn xn
  let g := fun z => 1+(w z)^4+δ⁻¹^2*(t n z)^2+δ⁻¹^4*(x n z)^4
  have gi : Integrable g μ := (IA.add ((ti n).const_mul _)).add ((xi n).const_mul _)
  have pay : (∫ z,g z ∂μ)≤A := by
    dsimp only [g,A]
    rw [integral_add (f:=fun z => 1+(w z)^4+δ⁻¹^2*(t n z)^2) (g:=fun z => δ⁻¹^4*(x n z)^4) (IA.add ((ti n).const_mul _)) ((xi n).const_mul _),integral_add (f:=fun z => 1+(w z)^4) (g:=fun z => δ⁻¹^2*(t n z)^2) IA ((ti n).const_mul _),integral_const_mul,integral_const_mul]
    have T := mul_le_mul_of_nonneg_left tn.le (show 0≤δ⁻¹^2 by positivity)
    have X := mul_le_mul_of_nonneg_left xn.le (show 0≤δ⁻¹^4 by positivity)
    rw [←mul_pow,inv_mul_cancel₀ dp.ne',one_pow] at T X
    linarith only [T,X]
  have dom : ∀ᵐ z ∂μ,|f n z|≤(4*M*δ)*g z := (bound n).mono fun z hz => by
    have b := mul_le_mul_of_nonneg_left (local_contact_jet_error_price (w z) (t n z) (x n z) δ dp) mp
    simp only [div_eq_mul_inv,mul_pow] at b
    exact hz.trans (b.trans_eq (by dsimp only [g]; ring))
  have C := integral_mono_ae (fi n).abs (gi.const_mul _) dom
  rw [integral_const_mul] at C
  have N := norm_integral_le_integral_norm (f n) (μ:=μ)
  simp only [Real.norm_eq_abs] at N
  rw [Real.dist_eq,sub_zero]
  exact ((N.trans C).trans (mul_le_mul_of_nonneg_left pay (by positivity))).trans_lt target
end KS.Stability