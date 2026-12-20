import KS.Stability.Ritz.ModeLedgerFixedMoments
import KS.Stability.Ritz.ModeLedgerDifferential
import KS.Stability.Ritz.ReflectedSlots
open Set MeasureTheory Metric Filter
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields ShotIntegerCertificate

theorem physical_square {r ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19)
    (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {p : ℝ×ℝ} (hp : p∈closedBall centerP (1/10^10:ℝ))
    (f : ℝ→ℝ) (odd : Bool) (diff : DifferentiableAt ℝ f 0)
    (parity : ∀ t,f (-t)=(if odd then -f t else f t))
    (hf : ∀ x≥0,AbsolutelyContinuousOnInterval f 0 x)
    (hd : ∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (gi : MemLp (deriv (deriv f)) 2 ritzHalfMeasure) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let q := fun x => -1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n x).re
    let U:=shockExtend (-1) q
    let F:=fun (k j:ℕ) (x:ℝ)=>iteratedDeriv j (fun y=>(q y)^k) x
    let V:=fun x=> -(3/40)*F 4 4 x-F 1 1 x/2+(3/40)*F 5 1 x-(3/40)*ε*F 4 2 x
    let D:=fun x=>(3/10)*F 4 2 x
    let B:=fun x=>(3/10:ℝ)*iteratedDeriv 2 (fun y=>(U y)^4) x
    let A:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(U y)^4) x-(1/2:ℝ)*deriv U x+
      (3/40:ℝ)*deriv (fun y=>(U y)^5) x-(ε/4)*B x
    let μ:=ritzHalfMeasure
    let g:=deriv (deriv f)
    shotFull ε z 0 p=1 → shotFull ε z 2 p=0 →
    0<shockRitzFreeScalar V D odd →
    0.03*(∫ x,(g x)^2 ∂μ)≤(∫ x,(1-3/20*(q x)^4)*(g x)^2 ∂μ)+schurValue V D g odd →
    0.03*(∫ x,(g x)^2 ∂μ)+shockRitzFreeScalar V D odd*((if odd then deriv f 0 else f 0)+
      (∫ s,shockRitzFreeRow V D odd s*g s ∂μ)/shockRitzFreeScalar V D odd)^2≤(∫ x,(1-3/20*(U x)^4)*(g x)^2 ∂μ)+
      (∫ x,B x*(deriv f x)^2 ∂μ)+(∫ x,A x*(f x)^2 ∂μ) := by
  intro z q U F V D B A μ g h0 h2 cp margin
  obtain ⟨_,_,_,_,tv,td⟩:=qualified_moments ep small rl ru rt hp h0 h2
  have eq (x:ℝ) (hx:0<x):A x=V x ∧ B x=D x:=shock_ritz_reflected_slots q ε hx
  have vm:Measurable V:=by
    have m (k j:ℕ):Measurable (F k (j+1)):=by dsimp only [F];rw [iteratedDeriv_succ];exact measurable_deriv _
    have f44:=m 4 3;have f11:=m 1 0;have f51:=m 5 0;have f42:=m 4 1
    dsimp only [V];fun_prop (disch:=first | exact f44 | exact f11 | exact f51 | exact f42)
  have dm:Measurable D:=by dsimp only [D,F];apply Measurable.const_mul;rw [show 2=1+1 by decide,iteratedDeriv_succ];exact measurable_deriv _
  have tV : IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0):=by
    apply (show IntegrableOn (fun x=>|A x| *(1+x)^3) (Set.Ioi 0) volume from tv).congr_fun _ measurableSet_Ioi
    intro x hx;exact congrArg (fun y:ℝ=>|y| *(1+x)^3) (eq x hx).1
  have tD : IntegrableOn (fun x=>|D x| *(1+x)) (Ioi 0):=by
    apply (show IntegrableOn (fun x=>|B x| *(1+x)) (Set.Ioi 0) volume from td).congr_fun _ measurableSet_Ioi
    intro x hx;exact congrArg (fun y:ℝ=>|y| *(1+x)) (eq x hx).2
  have good : ∀ᵐ x ∂μ,0<x := ae_restrict_mem measurableSet_Ioi
  have Eu : (∫ x,(1-3/20*(U x)^4)*(g x)^2 ∂μ)=∫ x,(1-3/20*(q x)^4)*(g x)^2 ∂μ := by
    apply integral_congr_ae;filter_upwards [good] with x hx;simp [U,shockExtend,not_lt.mpr hx.le]
  have Ea : (∫ x,A x*(f x)^2 ∂μ)=∫ x,V x*(f x)^2 ∂μ :=
    integral_congr_ae (good.mono (fun x hx=>congrArg (·*(f x)^2) (eq x hx).1))
  have Eb : (∫ x,B x*(deriv f x)^2 ∂μ)=∫ x,D x*(deriv f x)^2 ∂μ :=
    integral_congr_ae (good.mono (fun x hx=>congrArg (·*(deriv f x)^2) (eq x hx).2))
  rw [Eu,Ea,Eb]
  rw [←differential_square_from_schur (fun x=>1-3/20*(q x)^4) V D f odd diff parity hf hd vm dm tV tD gi cp]
  exact add_le_add margin le_rfl

theorem physical_differential {r ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19)
    (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {p : ℝ×ℝ} (hp : p∈closedBall centerP (1/10^10:ℝ))
    (f : ℝ→ℝ) (odd : Bool) (diff : DifferentiableAt ℝ f 0)
    (parity : ∀ t,f (-t)=(if odd then -f t else f t))
    (hf : ∀ x≥0,AbsolutelyContinuousOnInterval f 0 x)
    (hd : ∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (gi : MemLp (deriv (deriv f)) 2 ritzHalfMeasure) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let q := fun x => -1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n x).re
    let U:=shockExtend (-1) q
    let F:=fun (k j:ℕ) (x:ℝ)=>iteratedDeriv j (fun y=>(q y)^k) x
    let V:=fun x=> -(3/40)*F 4 4 x-F 1 1 x/2+(3/40)*F 5 1 x-(3/40)*ε*F 4 2 x
    let D:=fun x=>(3/10)*F 4 2 x
    let B:=fun x=>(3/10:ℝ)*iteratedDeriv 2 (fun y=>(U y)^4) x
    let A:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(U y)^4) x-(1/2:ℝ)*deriv U x+
      (3/40:ℝ)*deriv (fun y=>(U y)^5) x-(ε/4)*B x
    let μ:=ritzHalfMeasure
    let g:=deriv (deriv f)
    shotFull ε z 0 p=1 → shotFull ε z 2 p=0 →
    0<shockRitzFreeScalar V D odd →
    0.03*(∫ x,(g x)^2 ∂μ)≤(∫ x,(1-3/20*(q x)^4)*(g x)^2 ∂μ)+schurValue V D g odd →
    0.03*(∫ x,(g x)^2 ∂μ)≤(∫ x,(1-3/20*(U x)^4)*(g x)^2 ∂μ)+
      (∫ x,B x*(deriv f x)^2 ∂μ)+(∫ x,A x*(f x)^2 ∂μ) := by
  intro z q U F V D B A μ g h0 h2 cp margin
  have H:=physical_square ep small rl ru rt hp f odd diff parity hf hd gi h0 h2 cp margin
  exact le_trans (le_add_of_nonneg_right (mul_nonneg cp.le (sq_nonneg _))) H

end KS.Stability.RitzModeLedger
