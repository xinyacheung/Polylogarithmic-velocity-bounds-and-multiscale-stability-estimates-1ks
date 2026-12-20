import KS.Stability.FiniteIntervals.HLActualCapEntropyIntegral
open MeasureTheory
namespace KS.Stability
/-- Divide the true entropy inequality by its mass, preserving the
coefficient on the second moment and the measured covariance term. -/
theorem finite_HL_normalize_entropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w j v cov edge : Ω → ℝ) (eps temp ν cost pen D : ℝ)
    (hw : Integrable w μ) (hj : Integrable (fun x => w x*(j x)^2) μ)
    (hv : Integrable (fun x => w x*(v x)^4) μ) (h₂ : Integrable (fun x => w x*(v x)^2) μ)
    (hc : Integrable cov μ) (_hr : Integrable edge μ) (hA : 0<∫ x,w x ∂μ) :
    let A := ∫ x,w x ∂μ
    let V := (∫ x,w x*(v x)^2 ∂μ)/A
    let G := temp*ν*((∫ x,w x*(j x)^2 ∂μ)/A)
    let M₄ := (∫ x,w x*(v x)^4 ∂μ)/A
    (∫ x,w x*((v x)^4/12+V*(v x)^2/4+(1-5*eps)*temp*ν*(j x)^2) ∂μ) ≤
      (∫ x,cov x+cost*w x*(D^2+(v x)^4+V^2)+pen*w x*(v x)^2 ∂μ)+(∫ x,edge x ∂μ) →
    M₄/12+V^2/4+(1-5*eps)*G≤(∫ x,cov x ∂μ)/A+cost*(D^2+M₄+V^2)+pen*V+(∫ x,edge x ∂μ)/A := by
  intro A V G M₄ raw
  let a := (1-5*eps)*temp*ν
  have L : (∫ x,w x*((v x)^4/12+V*(v x)^2/4+a*(j x)^2) ∂μ)=
      (1/12 : ℝ)*(∫ x,w x*(v x)^4 ∂μ)+(V/4)*(∫ x,w x*(v x)^2 ∂μ)+a*(∫ x,w x*(j x)^2 ∂μ) := by
    calc _ = ∫ x,((1/12 : ℝ)*(w x*(v x)^4)+(V/4)*(w x*(v x)^2))+a*(w x*(j x)^2) ∂μ := by
           congr 1; ext x; ring
         _ = _ := by
           have X := integral_add ((hv.const_mul (1/12)).add (h₂.const_mul (V/4))) (hj.const_mul a)
           have Y := integral_add (hv.const_mul (1/12)) (h₂.const_mul (V/4))
           simp only [Pi.add_apply] at X Y
           rw [X,Y,integral_const_mul,integral_const_mul,integral_const_mul]
  let b := cost*(D^2+V^2)
  have R : (∫ x,cov x+cost*w x*(D^2+(v x)^4+V^2)+pen*w x*(v x)^2 ∂μ)=
      (∫ x,cov x ∂μ)+b*A+cost*(∫ x,w x*(v x)^4 ∂μ)+pen*(∫ x,w x*(v x)^2 ∂μ) := by
    calc _ = ∫ x,((cov x+b*w x)+cost*(w x*(v x)^4))+pen*(w x*(v x)^2) ∂μ := by
           congr 1; ext x; dsimp only [b]; ring
         _ = _ := by
           have X := integral_add ((hc.add (hw.const_mul b)).add (hv.const_mul cost)) (h₂.const_mul pen)
           have Y := integral_add (hc.add (hw.const_mul b)) (hv.const_mul cost)
           have Z := integral_add hc (hw.const_mul b)
           simp only [Pi.add_apply] at X Y Z
           rw [X,Y,Z,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [L,R] at raw
  have m₂ : V*A=∫ x,w x*(v x)^2 ∂μ := div_mul_cancel₀ _ hA.ne'
  have m₄ : M₄*A=∫ x,w x*(v x)^4 ∂μ := div_mul_cancel₀ _ hA.ne'
  have gg : G*A=temp*ν*(∫ x,w x*(j x)^2 ∂μ) := by
    dsimp only [G]; rw [mul_assoc,div_mul_cancel₀ _ hA.ne']
  have divA (u : ℝ) : (u/A)*A=u := div_mul_cancel₀ _ hA.ne'
  apply (le_of_mul_le_mul_right _ (show 0<A from hA))
  dsimp only [a,b] at raw
  linear_combination raw + (V/4-pen)*m₂ + (1/12-cost)*m₄ + (1-5*eps)*gg -
    divA (∫ x,cov x ∂μ) - divA (∫ x,edge x ∂μ)

end KS.Stability
