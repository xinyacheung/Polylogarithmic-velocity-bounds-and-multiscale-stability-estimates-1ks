import KS.Stability.FiniteIntervals.HLGibbsMass
open MeasureTheory
namespace KS.Stability
/-- Central second moment and its exact cancellation in the same Gibbs
mass used for both conservation laws. No division by the variance occurs. -/
theorem finite_HL_centered_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w u : Ω → ℝ) (hw : Integrable w μ)
    (hu : Integrable (fun x => w x*u x) μ) (hu₂ : Integrable (fun x => w x*(u x)^2) μ)
    (Apos : 0<∫ x,w x ∂μ) :
    let A := ∫ x,w x ∂μ
    let m := (∫ x,w x*u x ∂μ)/A
    let V := (∫ x,w x*(u x-m)^2 ∂μ)/A
    (∫ x,w x*(u x-m) ∂μ)=0 ∧ (∫ x,w x*((u x-m)^2-V) ∂μ)=0 ∧
      (∫ x,w x*(u x)^2 ∂μ)/A=m^2+V := by
  intro A m V
  have pos : 0<A := Apos
  have mid : m*A=∫ x,w x*u x ∂μ := div_mul_cancel₀ _ pos.ne'
  have var : V*A=∫ x,w x*(u x-m)^2 ∂μ := div_mul_cancel₀ _ pos.ne'
  have hI : Integrable (fun x => w x*(u x-m)^2) μ := by
    convert (hu₂.sub (hu.const_mul (2*m))).add (hw.const_mul (m^2)) using 1
    ext x; dsimp; ring
  have expand : (∫ x,w x*(u x-m)^2 ∂μ)=(∫ x,w x*(u x)^2 ∂μ)-
      (2*m)*(∫ x,w x*u x ∂μ)+m^2*A := by
    calc _ = ∫ x,(w x*(u x)^2-2*m*(w x*u x))+m^2*w x ∂μ := by congr 1; ext x; ring
         _ = _ := by
           have add := integral_add (hu₂.sub (hu.const_mul (2*m))) (hw.const_mul (m^2))
           simp only [Pi.sub_apply] at add
           rw [add,
                          integral_sub hu₂ (hu.const_mul _),integral_const_mul,integral_const_mul]
  have centered (v : Ω → ℝ) (hv : Integrable (fun x => w x*v x) μ) (c : ℝ)
      (hc : c*A=∫ x,w x*v x ∂μ) : (∫ x,w x*(v x-c) ∂μ)=0 := by
    calc _ = ∫ x,w x*v x-c*w x ∂μ := by congr 1; ext; ring
         _ = _ := by rw [integral_sub hv (hw.const_mul c),integral_const_mul,←hc]; exact sub_self _
  refine ⟨centered u hu m mid,centered (fun x => (u x-m)^2) hI V var,?_⟩
  apply (div_eq_iff pos.ne').mpr
  rw [←mid] at expand
  linarith only [expand,var]
end KS.Stability


