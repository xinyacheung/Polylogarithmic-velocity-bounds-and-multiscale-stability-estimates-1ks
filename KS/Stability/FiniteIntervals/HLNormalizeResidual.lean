import KS.Stability.FiniteIntervals.HLCapResidualIntegral
open MeasureTheory
namespace KS.Stability
/-- Normalize the signed residual inequality by the identical positive mass
used in the entropy identity. The sign is selected before invoking the bound. -/
theorem finite_HL_normalize_residual {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w e j v : Ω → ℝ) (ringFlux : ℝ → Ω → ℝ) (D eps temp ν η B : ℝ)
    (hw : Integrable w μ) (hj : Integrable (fun x => w x*(j x)^2) μ)
    (hv : Integrable (fun x => w x*(v x)^4) μ) (hA : 0<∫ x,w x ∂μ)
    (hR : ∀ σ, |σ|≤1 → Integrable (ringFlux σ) μ)
    (raw : ∀ σ, |σ|≤1 → (∫ x,σ*D*w x*e x ∂μ)≤
      ∫ x,eps*temp*ν*w x*(j x)^2+(ν/temp^3)*(2*(B^2+4)/(4*eps))*w x*D^2+
        (η/temp)*w x*(3*D^2+(v x)^4)+ringFlux σ x ∂μ) :
    let A := ∫ x,w x ∂μ
    let er := (∫ x,w x*e x ∂μ)/A
    let G := temp*ν*((∫ x,w x*(j x)^2 ∂μ)/A)
    let M₄ := (∫ x,w x*(v x)^4 ∂μ)/A
    ∃ σ : ℝ, |σ|≤1 ∧ D*|er|≤eps*G+(ν/temp^3)*(2*(B^2+4)/(4*eps))*D^2+
       (η/temp)*(3*D^2+M₄)+(∫ x,ringFlux σ x ∂μ)/A := by
  intro A er G M₄
  obtain ⟨σ,hs,sign⟩ : ∃ σ : ℝ, |σ|≤1 ∧ σ*er=|er| := by
    by_cases h : 0≤er
    · exact ⟨1,by norm_num,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,by norm_num,by simp [abs_of_neg (lt_of_not_ge h)]⟩
  let c := (ν/temp^3)*(2*(B^2+4)/(4*eps))
  let k := η/temp
  have H := raw σ hs
  have L : (∫ x,σ*D*w x*e x ∂μ)=(σ*D)*(∫ x,w x*e x ∂μ) := by
    rw [←integral_const_mul]; congr 1; ext x; ring
  have R : (∫ x,eps*temp*ν*w x*(j x)^2+c*w x*D^2+k*w x*(3*D^2+(v x)^4)+ringFlux σ x ∂μ)=
      eps*temp*ν*(∫ x,w x*(j x)^2 ∂μ)+(c*D^2+k*(3*D^2))*A+k*(∫ x,w x*(v x)^4 ∂μ)+(∫ x,ringFlux σ x ∂μ) := by
    let a := eps*temp*ν
    let b := c*D^2+k*(3*D^2)
    calc _ = ∫ x,((a*(w x*(j x)^2)+b*w x)+k*(w x*(v x)^4))+ringFlux σ x ∂μ := by
           congr 1; ext x; dsimp only [a,b]; ring
         _ = _ := by
           have X := integral_add (((hj.const_mul a).add (hw.const_mul b)).add (hv.const_mul k)) (hR σ hs)
           have Y := integral_add ((hj.const_mul a).add (hw.const_mul b)) (hv.const_mul k)
           have Z := integral_add (hj.const_mul a) (hw.const_mul b)
           simp only [Pi.add_apply] at X Y Z
           rw [X,Y,Z,integral_const_mul,integral_const_mul,integral_const_mul]
  change _ ≤ ∫ x,eps*temp*ν*w x*(j x)^2+c*w x*D^2+k*w x*(3*D^2+(v x)^4)+ringFlux σ x ∂μ at H
  rw [L,R] at H
  refine ⟨σ,hs,?_⟩
  rw [←sign]
  dsimp only [er,G,M₄]
  change D*(σ*((∫ x,w x*e x ∂μ)/A)) ≤ eps*(temp*ν*((∫ x,w x*(j x)^2 ∂μ)/A))+c*D^2+
    k*(3*D^2+(∫ x,w x*(v x)^4 ∂μ)/A)+(∫ x,ringFlux σ x ∂μ)/A
  calc _ = ((σ*D)*(∫ x,w x*e x ∂μ))/A := by ring
       _ ≤ _ := div_le_div_of_nonneg_right H (show 0≤A from hA.le)
       _ = _ := by field_simp [show A≠0 from hA.ne']; ring

end KS.Stability
