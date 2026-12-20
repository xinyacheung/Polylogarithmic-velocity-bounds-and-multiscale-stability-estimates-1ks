import KS.Stability.Ritz.ModeLedgerRange
import KS.Stability.Reverse.JointSmoothShockProfile
import KS.Stability.Ritz.PositiveJetDecay
import KS.Stability.Ritz.DecayingCoefficients
import KS.Stability.Ritz.QuarticPolynomial
open Set Metric
namespace KS.Stability.RitzModeLedger
open ShotIntegerCertificate

private theorem abs_extend (f:ℝ→ℝ) (s:ℝ) (hs:|s|=1) (x:ℝ) :
    |shockExtend s f x|=|f (|x|)| := by
  by_cases hx:x<0
  · simp [shockExtend,hx,abs_mul,hs,abs_of_neg hx]
  · simp [shockExtend,hx,abs_of_nonneg (le_of_not_gt hx)]

theorem fixed_jet_envelope {r:ℝ} (rl:99/100≤r) (ru:r≤1) (rt:r^3+0*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall centerP (1/10^10:ℝ)) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*(0:ℝ))/2⟩
    let G:=fun (j:ℕ) (x:ℝ)=>(∑' n,shockSpatialLayer 0 z (shotArg p) j n x).re
    let Φ:=shockExtend (-1) (fun x=> -1+G 0 x)
    shotFull 0 z 0 p=1 → shotFull 0 z 2 p=0 →
    ContDiff ℝ 6 Φ ∧ (∀ x,iteratedDeriv 4 Φ x+Φ x*deriv Φ x=0) ∧
    ∀ x,∀ j:ℕ,1≤j → j≤4 → |iteratedDeriv j Φ x|≤100*Real.exp (-(1/3:ℝ)*|x|) := by
  intro z G Φ h0 h2
  obtain ⟨_,_,prof,_⟩:=qualified_profile (ε:=0) (by norm_num) (by norm_num) rl ru rt hp h0 h2
  let J1:=shockExtend 1 (G 1)
  let J2:=shockExtend (-1) (G 2)
  let J3:=shockExtend 1 (G 3)
  let J4:=shockExtend (-1) (G 4)
  have jt(x:ℝ):= (prof x).2
  have sm:=reverse_joint_smooth_shock_profile 0 Φ J1 J2 J3 J4 jt 6
  have d1 : deriv Φ=J1:=funext (fun x=>(jt x).1.deriv)
  have d2 : deriv J1=J2:=funext (fun x=>(jt x).2.1.deriv)
  have d3 : deriv J2=J3:=funext (fun x=>(jt x).2.2.1.deriv)
  have d4 : deriv J3=J4:=funext (fun x=>(jt x).2.2.2.1.deriv)
  have eq1 : iteratedDeriv 1 Φ=J1:=by rw [iteratedDeriv_one,d1]
  have eq2 : iteratedDeriv 2 Φ=J2:=by rw [show 2=1+1 by decide,iteratedDeriv_succ,eq1,d2]
  have eq3 : iteratedDeriv 3 Φ=J3:=by rw [show 3=2+1 by decide,iteratedDeriv_succ,eq2,d3]
  have eq4 : iteratedDeriv 4 Φ=J4:=by rw [show 4=3+1 by decide,iteratedDeriv_succ,eq3,d4]
  refine ⟨sm.1,fun x=>?_,?_⟩
  · rw [eq4,d1];simpa only [zero_mul,add_zero] using (jt x).2.2.2.2
  · intro x j j1 j4
    have disk:=(whole_arg (show p∈closedBall centerP (shotR:ℝ) from (Metric.closedBall_subset_closedBall (by norm_num [shotR])) hp)).2.le
    obtain ⟨_,a,b,c,d⟩:=actual_shooting_jet_decay (ε:=0) (by norm_num) (by norm_num) rl ru rt _ disk |x| (abs_nonneg _)
    interval_cases j
    · rw [eq1,show |J1 x|=|G 1 (|x|)| from abs_extend _ _ (by norm_num) _];exact a
    · rw [eq2,show |J2 x|=|G 2 (|x|)| from abs_extend _ _ (by norm_num) _];exact b
    · rw [eq3,show |J3 x|=|G 3 (|x|)| from abs_extend _ _ (by norm_num) _];exact c
    · rw [eq4,show |J4 x|=|G 4 (|x|)| from abs_extend _ _ (by norm_num) _];exact d

end KS.Stability.RitzModeLedger
