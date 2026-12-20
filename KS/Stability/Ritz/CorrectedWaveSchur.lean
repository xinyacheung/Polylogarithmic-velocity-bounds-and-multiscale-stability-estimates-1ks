import KS.Stability.Ritz.CorrectedWaveMoments
import KS.Stability.Ritz.ScriptSector
import KS.Stability.Ritz.PositiveJetDecay
import KS.Stability.Ritz.DecayingCoefficients
import KS.Stability.Ritz.DecayingMoments
open Complex Set Metric MeasureTheory
namespace KS.Stability.ShotIntegerCertificate
theorem actual_corrected_quartic_schur {ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let u : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),
    let G:=fun (j : ℕ) (x : ℝ)=>(∑' n,shockSpatialLayer ε u (shotArg p) j n x).re
    let U:=shockExtend (-1) (fun x=> -1+G 0 x)
    let F:=fun x=>(U x)^4
    let V0:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 F x-(1/2:ℝ)*deriv U x+(3/40:ℝ)*deriv (fun z=>(U z)^5) x
    let D:=fun x=>(3/10:ℝ)*iteratedDeriv 2 F x
    let V:=fun x=>V0 x-(ε/4)*D x
    let w:=fun x=>1-3*(U x)^4/20
    U 0=0 ∧ G 2 0=0 ∧ ∀ (f : ℝ→ℝ) (odd : Bool),
    DifferentiableAt ℝ f 0 → (∀ t,f (-t)=(if odd then -f t else f t)) →
    (∀ x≥0,AbsolutelyContinuousOnInterval f 0 x) → (∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x) →
    let μ:=ritzHalfMeasure
    let j : ℕ:=if odd then 1 else 0
    let c:=(∫ x in Ioi (0:ℝ),V x*x^(2*j))+(if odd then ∫ x in Ioi (0:ℝ),D x else 0)
    let b:=fun t=>(∫ x in Ici t,V x*x^j*(x-t))+(if odd then ∫ x in Ici t,D x else 0)
    let T0:=fun v=>(∫ x in Ici v,V x*(x-v)^2)+∫ x in Ici v,D x
    let T1:=fun v=>∫ x in Ici v,V x*(x-v)
    let g:=deriv (deriv f)
    let a:=if odd then deriv f 0 else f 0
    let B:=∫ p:ℝ×ℝ,shockRitzKernel T0 T1 p.1 p.2*g p.1*g p.2 ∂μ.prod μ
    let β:=∫ s,b s*g s ∂μ
    IntegrableOn (fun s=>(g s)^2) (Ioi 0) → 0<c →
    (∫ x,w x*(g x)^2 ∂μ)+(∫ x,D x*(deriv f x)^2 ∂μ)+(∫ x,V x*(f x)^2 ∂μ)=
      (∫ x,w x*(g x)^2 ∂μ)+(B-β^2/c)+c*(a+β/c)^2 := by
  obtain ⟨r,rl,ru,rt,p,hp,h⟩:=actual_shooting_corrected_ritz_moments ep small
  refine ⟨r,rl,ru,rt,?_⟩;intro u
  refine ⟨p,hp,?_⟩;intro G U F V0 D V w
  obtain ⟨h0,h2,cv,cd,iv,id⟩:=h
  refine ⟨h0,h2,?_⟩
  intro f odd diff parity hf hd
  exact shock_ritz_script_sector w V D f odd diff parity hf hd cv.measurable cd.measurable iv id
end KS.Stability.ShotIntegerCertificate