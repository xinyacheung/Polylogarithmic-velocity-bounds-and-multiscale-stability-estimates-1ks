import KS.Stability.FiniteIntervals.HLAverageDefect
open MeasureTheory
namespace KS.Stability
theorem finite_HL_weighted_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w f : Ω → ℝ) (hw : Integrable w μ) (k : ℝ) (pos : ∀ᵐ x ∂μ,0≤w x)
    (bound : ∀ᵐ x ∂μ,w x≠0 → |f x|≤k) :
    |∫ x,w x*f x ∂μ| ≤ k*(∫ x,w x ∂μ) := by
  rw [←integral_const_mul,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hw.const_mul _)
  filter_upwards [pos,bound] with x hx bx
  by_cases zero : w x=0
  · simp [zero]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx,mul_comm k]
    exact mul_le_mul_of_nonneg_left (bx zero) hx

theorem finite_HL_average_slope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w u dx edge : Ω → ℝ) (temp m₀ α : ℝ) (hw : Integrable w μ)
    (hu : Integrable (fun x => w x*u x) μ) (hd : Integrable (fun x => w x*dx x) μ)
    (hJ : Integrable edge μ) (pos : ∀ᵐ x ∂μ,0≤w x)
    (bound : ∀ᵐ x ∂μ,w x≠0 → |dx x|≤α)
    (Apos : 0<∫ x,w x ∂μ) (hp : 0<temp)
    (eq : (∫ x, w x*(m₀+dx x-u x)/temp + edge x ∂μ)=0) :
    let A := ∫ x,w x ∂μ
    let m := (∫ x,w x*u x ∂μ)/A
    |m-m₀|≤α+temp*|∫ x,edge x ∂μ|/A := by
  intro A m
  have E (x) : w x*(m₀+dx x-u x)/temp+edge x=(m₀*w x+w x*dx x-w x*u x)/temp+edge x := by ring
  simp_rw [E] at eq
  have hs := (hw.const_mul m₀).add hd
  have a₃ := integral_add ((hs.sub hu).div_const temp) hJ
  have a₂ := integral_sub hs hu
  simp only [Pi.sub_apply,Pi.add_apply] at a₂ a₃
  rw [a₃,integral_div,a₂,integral_add (hw.const_mul m₀) hd,integral_const_mul] at eq
  have M := (div_eq_iff hp.ne').mp (eq_neg_of_add_eq_zero_left eq)
  have bd := finite_HL_weighted_abs μ w dx hw α pos bound
  change _≤α*A at bd
  have mA : m*A=∫ x,w x*u x ∂μ := div_mul_cancel₀ _ Apos.ne'
  have H : (m-m₀)*A=(∫ x,w x*dx x ∂μ)+temp*(∫ x,edge x ∂μ) := by
    change m₀*A+_-_=_ at M
    linarith only [M,mA]
  have B := abs_add_le (∫ x,w x*dx x ∂μ) (temp*(∫ x,edge x ∂μ))
  rw [←H,abs_mul,abs_of_pos Apos,abs_mul,abs_of_pos hp] at B
  apply le_of_mul_le_mul_right _ Apos
  rw [add_mul,div_mul_cancel₀ _ Apos.ne']
  linarith only [B,bd]
end KS.Stability


