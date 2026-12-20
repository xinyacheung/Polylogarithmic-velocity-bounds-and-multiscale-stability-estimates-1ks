import KS.Stability.Ritz.MomentIntegrability
import KS.Stability.Ritz.HalflineKernelData
import KS.Stability.Ritz.ParityJets
open Set MeasureTheory
namespace KS.Stability
/-- The actual weighted differential form of a real half-line parity test
equals its unprojected continuous Schur form, with just its one free trace.
All square and rank Fubini exchanges follow from the coefficient moments. -/
theorem shock_ritz_actual_sector_integrability (_w V D f : ℝ→ℝ) (odd : Bool)
    (_diff : DifferentiableAt ℝ f 0) (parity : ∀ t,f (-t)=(if odd then -f t else f t))
    (_hf : ∀ x≥0,AbsolutelyContinuousOnInterval f 0 x)
    (hd : ∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (vm : Measurable V) (dm : Measurable D)
    (iv : IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0))
    (iD : IntegrableOn (fun x=>|D x| *(1+x)) (Ioi 0)) :
    let μ:=ritzHalfMeasure
    let _a:=if odd then deriv f 0 else f 0
    let e:=fun x : ℝ=>if odd then x else 1
    let d:=fun _ : ℝ=>if odd then (1:ℝ) else 0
    let g:=deriv (deriv f)
    let _c:=(∫ x,V x*(e x)^2 ∂μ)+∫ x,D x*(d x)^2 ∂μ
    let rank:=fun (A E : ℝ→ℝ) (K : ℝ→ℝ→ℝ)=>∫ s,(∫ x,A x*E x*K x s ∂μ)*g s ∂μ
    let _b:=rank V e ritzRamp+rank D d ritzStep
    let kern:=fun (A : ℝ→ℝ) (K : ℝ→ℝ→ℝ)=>∫ p : ℝ×ℝ,
      (∫ x,A x*K x p.1*K x p.2 ∂μ)*g p.1*g p.2 ∂μ.prod μ
    let _B:=kern V ritzRamp+kern D ritzStep
    IntegrableOn (fun s=>(g s)^2) (Ioi 0) →
    let pay:=fun (A E : ℝ→ℝ) (K : ℝ→ℝ→ℝ)=>
      Integrable (fun s=>(∫ x,A x*E x*K x s ∂μ)*g s) μ ∧
      Integrable (fun p:ℝ×ℝ=>(∫ x,A x*K x p.1*K x p.2 ∂μ)*g p.1*g p.2) (μ.prod μ)
    pay V e ritzRamp ∧ pay D d ritzStep := by
  intro μ a e d g c rank b kern B gi pay
  let E:=∫ s in Ioi (0:ℝ),(g s)^2
  have E0 : 0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have gm : Measurable g:=measurable_deriv _
  have locg (x : ℝ) (xp : 0≤x) : IntervalIntegrable g volume 0 x:=(hd x xp).intervalIntegrable_deriv
  obtain ⟨⟨rm,ri⟩,⟨sm,si⟩⟩:=shock_ritz_halfline_kernel_data g gm locg
  have good : ∀ᵐ x ∂μ,0<x:=ae_restrict_mem measurableSet_Ioi
  have em : Measurable e:=by cases odd <;> first | exact measurable_const | exact measurable_id
  have dm' : Measurable d:=measurable_const
  have bound:=fun x xp=>shock_ritz_primitive_moments g xp (locg x xp) gi
  have Iv : Integrable (fun x=>|V x| *(1+(e x)^2+x^3*E)) μ:=by
    apply (iv.const_mul (3+E)).mono' ((continuous_abs.measurable.comp vm).mul ((measurable_const.add (em.pow_const 2)).add ((measurable_id.pow_const 3).mul measurable_const))).aestronglyMeasurable
    filter_upwards [good] with x xp
    change ‖|V x| *(1+(e x)^2+x^3*E)‖≤(3+E)*(|V x| *(1+x)^3)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ |V x| *((3+E)*(1+x)^3) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        cases odd <;> dsimp only [e] <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
          nlinarith only [E0,xp.le,sq_nonneg x,pow_nonneg xp.le 3,mul_nonneg E0 xp.le,mul_nonneg E0 (sq_nonneg x)]
      _ = _ := by ring
  have Id : Integrable (fun x=>|D x| *(1+(d x)^2+x*E)) μ:=by
    apply (iD.const_mul (3+E)).mono' ((continuous_abs.measurable.comp dm).mul ((measurable_const.add (dm'.pow_const 2)).add (measurable_id.mul measurable_const))).aestronglyMeasurable
    filter_upwards [good] with x xp
    change ‖|D x| *(1+(d x)^2+x*E)‖≤(3+E)*(|D x| *(1+x))
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ |D x| *((3+E)*(1+x)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        cases odd <;> dsimp only [d] <;> norm_num <;> linarith only [E0,xp.le]
      _ = _ := by ring
  exact ⟨shock_ritz_moment_integrability μ V e (fun x=>x^3*E) ritzRamp g a vm em rm ri Iv
    (good.mono (fun x xp=>(bound x xp.le).2)),
    shock_ritz_moment_integrability μ D d (fun x=>x*E) ritzStep g a dm dm' sm si Id
    (good.mono (fun x xp=>(bound x xp.le).1))⟩
end KS.Stability
