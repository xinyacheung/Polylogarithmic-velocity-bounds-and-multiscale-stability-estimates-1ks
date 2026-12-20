import KS.Stability.SeparatedScales.ForwardPhaseTrueHalf
import KS.Stability.SeparatedScales.ForwardPhaseRootTail
import KS.Stability.Reverse.JointBackgroundOriginRank
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set MeasureTheory Metric Filter
namespace KS.Stability.ForwardPhase

private theorem split (h:ℝ→ℝ) (hi:Integrable h):
    (∫ x,h x)=(∫ x,h (-x) ∂ritzHalfMeasure)+(∫ x,h x ∂ritzHalfMeasure):=by
  have H:=intervalIntegral.integral_Iic_add_Ioi (b:=(0:ℝ)) hi.integrableOn hi.integrableOn
  have Q:=integral_comp_neg_Ioi (0:ℝ) h
  rw [neg_zero] at Q
  rw [←H,←Q];rfl

theorem whole_rank {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (cp:ContDiff ℝ 2 (profile p)) (odd:∀ x,profile p (-x)= -profile p x)
    (di:Integrable (deriv (profile p))) (mass:(∫ x,deriv (profile p) x)= -2)
    (f:ℝ→ℝ) (cf:ContDiff ℝ 2 f) (hf:HasCompactSupport f):
    0.19*(∫ x,(deriv (deriv f) x)^2)≤(∫ x,(deriv (deriv f) x)^2)+
      (∫ x,deriv (profile p) x*(f x)^2)/2+(∫ x,deriv (profile p) x*f x)^2/4:=by
  let D:=deriv (profile p)
  have cd:Continuous D:=cp.continuous_deriv (by decide)
  have even (x:ℝ):D (-x)=D x:=by
    have H:(fun x=>profile p (-x))= -(profile p):=funext odd
    have J:=deriv_comp_neg (f:=profile p) (x:=x)
    rw [H,deriv.neg] at J;dsimp only [D];linarith
  have half (u:ℝ→ℝ) (cu:ContDiff ℝ 2 u) (hu:HasCompactSupport u):
      let E:=∫ s,(deriv (deriv u) s)^2 ∂ritzHalfMeasure
      0.19*E≤E+∫ s,(D s/2)*(u s-u 0)^2 ∂ritzHalfMeasure:=by
    have C1:ContDiff ℝ 1 u:=cu.of_le (by decide)
    have D1:ContDiff ℝ 1 (deriv u):=cu.deriv'
    have I:Integrable (fun s=>(deriv (deriv u) s)^2):=((D1.continuous_deriv (by decide)).pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two,Pi.mul_def] using (hu.deriv.deriv.mul_right (f':=deriv (deriv u))))
    exact true_half_rank hp _ u (cd.measurable.div_const 2) cu.continuous.measurable (fun x hx=>profile_tail hp hx)
      (fun x _=>C1.contDiffOn.absolutelyContinuousOnInterval)
      (fun x _=>D1.contDiffOn.absolutelyContinuousOnInterval) I.integrableOn (W6_weight _) (W6_compact_product _ _ cu.continuous hu)
  let v:=fun x=>f (-x)
  have cv:ContDiff ℝ 2 v:=cf.comp contDiff_id.neg
  have hv:HasCompactSupport v:=hf.comp_homeomorph (Homeomorph.neg ℝ)
  have d2 (x:ℝ):deriv (deriv v) x=deriv (deriv f) (-x):=by
    have H:=iteratedDeriv_comp_neg 2 f x
    simpa [iteratedDeriv_succ,v] using H
  have iF:Integrable (fun x=>D x*f x):=(cd.mul cf.continuous).integrable_of_hasCompactSupport hf.mul_left
  have supp:HasCompactSupport (fun x=>(f x)^2):=by simpa only [pow_two,Pi.mul_def] using hf.mul_right (f':=f)
  have iQ:Integrable (fun x=>D x*(f x)^2):=(cd.mul (cf.continuous.pow 2)).integrable_of_hasCompactSupport supp.mul_left
  have DF:ContDiff ℝ 1 (deriv f):=cf.deriv'
  have iD2:Integrable (fun s=>(deriv (deriv f) s)^2):=((DF.continuous_deriv (by decide)).pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two,Pi.mul_def] using (hf.deriv.deriv.mul_right (f':=deriv (deriv f))))
  have V (x:ℝ):D x*(f x-f 0)^2=D x*(f x)^2-(2*f 0)*(D x*f x)+(f 0)^2*D x:=by ring
  have iV:Integrable (fun x=>D x*(f x-f 0)^2):=by simp_rw [V];exact (iQ.sub (iF.const_mul _)).add (di.const_mul _)
  apply reverse_joint_background_free_rank D f di iF iQ mass
  have dv:deriv (fun x=>f x-f 0)=deriv f:=by funext x;exact deriv_sub_const _
  rw [dv,split _ iD2,split _ iV]
  have Pos:=half f cf hf
  have Neg:=half v cv hv
  simp only [d2,v,neg_zero] at Neg
  have J (u:ℝ→ℝ): (∫ x,(D x/2)*(u x-f 0)^2 ∂ritzHalfMeasure)=(∫ x,D x*(u x-f 0)^2 ∂ritzHalfMeasure)/2:=by
    simp_rw [show ∀ x,(D x/2)*(u x-f 0)^2=(D x*(u x-f 0)^2)/2 by intro x;ring];rw [integral_div]
  rw [J] at Pos;rw [J] at Neg
  simp only [even];linarith only [Pos,Neg]
end KS.Stability.ForwardPhase
