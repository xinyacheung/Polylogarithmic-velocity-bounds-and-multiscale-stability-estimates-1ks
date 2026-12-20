import KS.Stability.Ritz.HalflineJets
open Set MeasureTheory
namespace KS.Stability
/-- A differentiable even representative has zero slope trace, whereas an
odd representative has zero value trace, so just one free affine mode is
retained in each quadratic form. -/
theorem shock_ritz_parity_jets (f : ℝ→ℝ) (odd : Bool) (diff : DifferentiableAt ℝ f 0)
    (parity : ∀ t,f (-t)=(if odd then -f t else f t))
    (hf : ∀ x≥0,AbsolutelyContinuousOnInterval f 0 x)
    (hd : ∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x) :
    let a:=if odd then deriv f 0 else f 0
    let e:=fun x : ℝ=>if odd then x else 1
    let d:=if odd then (1:ℝ) else 0
    let g:=deriv (deriv f)
    ∀ x≥0,f x=a*e x+∫ s,ritzRamp x s*g s ∂ritzHalfMeasure ∧
      deriv f x=a*d+∫ s,ritzStep x s*g s ∂ritzHalfMeasure := by
  intro a e d g x xp
  obtain ⟨h,h'⟩:=shock_ritz_halfline_jets f xp (hf _ xp) (hd _ xp)
  cases odd with
  | false =>
    have eq : (fun t:ℝ=>f (-t))=f:=funext (by simpa using parity)
    have left : HasDerivAt f (deriv f 0) (-(0:ℝ)):=by simpa only [neg_zero] using diff.hasDerivAt
    have right : HasDerivAt (fun t:ℝ=> -t) (-1) 0:= (hasDerivAt_id (0:ℝ)).neg
    have D:=left.comp 0 right
    have hD : HasDerivAt (fun t : ℝ=>f (-t)) (deriv f 0*(-1)) 0:=by
      simpa only [Function.comp_def,neg_zero] using D
    rw [eq] at hD
    have zero : deriv f 0=0:=by linarith only [hD.deriv]
    simp only [a,e,d,g,Bool.false_eq_true,ite_false,mul_one,mul_zero,zero_add]
    simpa only [zero,mul_zero,add_zero,zero_add] using And.intro h h'
  | true =>
    have zero : f 0=0:=by have hh:=parity 0;simp only [neg_zero,ite_true] at hh;linarith
    simpa only [a,e,d,g,ite_true,zero,zero_add,mul_one,mul_comm (deriv f 0) x] using And.intro h h'
end KS.Stability
