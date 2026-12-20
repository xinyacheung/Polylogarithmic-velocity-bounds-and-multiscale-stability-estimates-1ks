import KS.Stability.Ritz.ModeLedgerFixedProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set MeasureTheory
namespace KS.Stability.RitzModeLedger

theorem physical_slots_even (ε : ℝ) (U : ℝ→ℝ) (odd : ∀ x,U (-x)= -U x) :
    let F:=fun x=>(U x)^4
    let B:=fun x=>(3/10:ℝ)*iteratedDeriv 2 F x
    let A:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 F x-(1/2:ℝ)*deriv U x+
      (3/40:ℝ)*deriv (fun y=>(U y)^5) x-(ε/4)*B x
    let W:=fun x=>1-(3/20:ℝ)*(U x)^4
    ∀ x,W (-x)=W x ∧ B (-x)=B x ∧ A (-x)=A x := by
  intro F B A W x
  have fe : (fun t=>F (-t))=F:=by funext t;dsimp only [F];rw [odd];ring
  have k2:=iteratedDeriv_comp_neg 2 F x
  have k4:=iteratedDeriv_comp_neg 4 F x
  rw [fe] at k2 k4
  norm_num at k2 k4
  have der (h:ℝ→ℝ) (ho:∀ t,h (-t)= -h t) : deriv h (-x)=deriv h x := by
    have H : (fun t=>h (-t))=(fun t=> -h t):=funext ho
    have D:=deriv_comp_neg (f:=h) (x:=x)
    rw [H] at D
    change deriv (-h) x = _ at D
    rw [deriv.neg] at D
    linarith
  have q5 (t): (U (-t))^5= -(U t)^5:=by rw [odd];ring
  have b : B (-x)=B x:=by dsimp only [B];rw [←k2]
  refine ⟨by dsimp only [W];rw [odd];ring,b,?_⟩
  dsimp only [A];rw [←k4,der U odd,der (fun y=>(U y)^5) q5,b]
end KS.Stability.RitzModeLedger
