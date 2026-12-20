import KS.Stability.FiniteIntervals.HLCenteredMoments
open MeasureTheory
namespace KS.Stability
/-- Exact, signed, normalized time-gradient balance. The mean is formed
with the same weight as the pressure and the variance. -/
theorem finite_HL_average_defect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w u e dt edge : Ω → ℝ) (temp m₀ D : ℝ)
    (hw : Integrable w μ) (hu : Integrable (fun x => w x*u x) μ)
    (hu₂ : Integrable (fun x => w x*(u x)^2) μ) (he : Integrable (fun x => w x*e x) μ)
    (hd : Integrable (fun x => w x*dt x) μ) (hJ : Integrable edge μ)
    (Apos : 0<∫ x,w x ∂μ) (hp : 0<temp)
    (eq : (∫ x, w x*(-(m₀^2/2)-D+dt x+(u x)^2/2-e x)/temp + edge x ∂μ)=0) :
    let A := ∫ x,w x ∂μ
    let m := (∫ x,w x*u x ∂μ)/A
    let V := (∫ x,w x*(u x-m)^2 ∂μ)/A
    D = V/2+(m^2-m₀^2)/2 + (∫ x,w x*dt x ∂μ)/A -
      (∫ x,w x*e x ∂μ)/A + temp*(∫ x,edge x ∂μ)/A := by
  intro A m V
  have pos : 0<A := Apos
  have Z := (finite_HL_centered_moments μ w u hw hu hu₂ Apos).2.2
  change (∫ x,w x*(u x)^2 ∂μ)/A=m^2+V at Z
  let c := -(m₀^2/2)-D
  have E (x) : w x*(-(m₀^2/2)-D+dt x+(u x)^2/2-e x)/temp + edge x =
      (c*w x+w x*dt x+(1/2:ℝ)*(w x*(u x)^2)-w x*e x)/temp+edge x := by dsimp [c]; ring
  simp_rw [E] at eq
  have h₁ := (hw.const_mul c).add hd
  have h₂ := h₁.add (hu₂.const_mul (1/2:ℝ))
  have h₃ := h₂.sub he
  have a₄ := integral_add (h₃.div_const temp) hJ
  have a₃ := integral_sub h₂ he
  have a₂ := integral_add h₁ (hu₂.const_mul (1/2:ℝ))
  have a₁ := integral_add (hw.const_mul c) hd
  simp only [Pi.sub_apply,Pi.add_apply] at a₄ a₃ a₂
  rw [a₄,integral_div,a₃,a₂,a₁,integral_const_mul,integral_const_mul] at eq
  change (c*A+_+_-_)/temp+_=0 at eq
  have balance := (div_eq_iff hp.ne').mp (eq_neg_of_add_eq_zero_left eq)
  have moments := (div_eq_iff pos.ne').mp Z
  dsimp only [c] at balance
  field_simp [pos.ne']
  nlinarith only [balance,moments]
end KS.Stability
