import KS.Stability.Ritz.ScriptSector
import KS.Stability.Ritz.ActualHighModes
import KS.Stability.Ritz.CurvatureKernel
open Set MeasureTheory Filter
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields

theorem differential_square_from_schur (w V D f : ℝ → ℝ) (odd : Bool)
    (diff : DifferentiableAt ℝ f 0) (parity : ∀ t,f (-t)=(if odd then -f t else f t))
    (hf : ∀ x≥0,AbsolutelyContinuousOnInterval f 0 x)
    (hd : ∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (vm : Measurable V) (dm : Measurable D)
    (iv : IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0))
    (iD : IntegrableOn (fun x=>|D x| *(1+x)) (Ioi 0)) :
    let g:=deriv (deriv f)
    let μ:=ritzHalfMeasure
    MemLp g 2 μ → 0<shockRitzFreeScalar V D odd →
      (∫ x,w x*(g x)^2 ∂μ)+schurValue V D g odd +
        shockRitzFreeScalar V D odd*((if odd then deriv f 0 else f 0)+
          (∫ s,shockRitzFreeRow V D odd s*g s ∂μ)/shockRitzFreeScalar V D odd)^2 =
        (∫ x,w x*(g x)^2 ∂μ)+(∫ x,D x*(deriv f x)^2 ∂μ)+(∫ x,V x*(f x)^2 ∂μ) := by
  intro g μ gi cp
  have good : ∀ᵐ x ∂μ,0<x := ae_restrict_mem measurableSet_Ioi
  have vx : IntegrableOn (fun x=>|V x| *x^3) (Ioi 0) := by
    apply iv.mono' ((continuous_abs.measurable.comp vm).mul (measurable_id.pow_const 3)).aestronglyMeasurable
    filter_upwards [good] with x hx
    change ‖|V x| *x^3‖≤|V x| *(1+x)^3
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    gcongr; linarith
  have dx : IntegrableOn (fun x=>|D x| *x) (Ioi 0) := by
    apply iD.mono' ((continuous_abs.measurable.comp dm).mul measurable_id).aestronglyMeasurable
    filter_upwards [good] with x hx
    change ‖|D x| *x‖≤|D x| *(1+x)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have K := shock_ritz_curvature_kernel V D g vm dm (measurable_deriv _) gi
    (fun x hx=>(hd x hx).intervalIntegrable_deriv) iv vx dx
  have S := shock_ritz_script_sector w V D f odd diff parity hf hd vm dm iv iD gi.integrable_sq cp
  let c:=shockRitzFreeScalar V D odd
  let β:=∫ s,shockRitzFreeRow V D odd s*g s ∂μ
  let a:=if odd then deriv f 0 else f 0
  change _ = _ + (_ - β^2/c) + c*(a+β/c)^2 at S
  rw [←K] at S
  exact S.symm

theorem differential_from_schur (w V D f : ℝ → ℝ) (odd : Bool)
    (diff : DifferentiableAt ℝ f 0) (parity : ∀ t,f (-t)=(if odd then -f t else f t))
    (hf : ∀ x≥0,AbsolutelyContinuousOnInterval f 0 x)
    (hd : ∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (vm : Measurable V) (dm : Measurable D)
    (iv : IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0))
    (iD : IntegrableOn (fun x=>|D x| *(1+x)) (Ioi 0)) :
    let g:=deriv (deriv f)
    let μ:=ritzHalfMeasure
    MemLp g 2 μ → 0<shockRitzFreeScalar V D odd →
      (∫ x,w x*(g x)^2 ∂μ)+schurValue V D g odd ≤
        (∫ x,w x*(g x)^2 ∂μ)+(∫ x,D x*(deriv f x)^2 ∂μ)+(∫ x,V x*(f x)^2 ∂μ) := by
  intro g μ gi cp
  rw [←differential_square_from_schur w V D f odd diff parity hf hd vm dm iv iD gi cp]
  exact le_add_of_nonneg_right (mul_nonneg cp.le (sq_nonneg _))

end KS.Stability.RitzModeLedger
