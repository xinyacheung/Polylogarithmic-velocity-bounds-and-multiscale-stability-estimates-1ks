import KS.Stability.Ritz.ActualResidual
import KS.Stability.ShockProfiles.ShootingActualWholeProfile
import KS.Stability.FiniteIntervals.HLTrueSeriesTailCap
open Complex Set Metric Finset MeasureTheory
namespace KS.Stability.ShotIntegerCertificate
/-- The selected shooting root, with the literal radius, supplies each
omitted coefficient moment without an assumed exponential envelope. -/
theorem actual_shooting_ritz_residual {ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),shotFull ε z 0 p=1 ∧ shotFull ε z 2 p=0 ∧
    let l:=ritzTrueLayer ε z (shotArg p)
    let P:=fun (k:ℕ) (y:ℝ)=>(-1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n y).re)^k
    let F:=fun (p j:ℕ) (x:ℝ)=>iteratedDeriv j (P p) x
    let S:=fun (p j:ℕ) (x:ℝ)=>(∑ n∈range 33,RitzMode.value (RitzMode.powerLayer l p n) x j).re
    let V:=fun (f:ℕ→ℕ→ℝ→ℝ) x=> -(3/40)*f 4 4 x-f 1 1 x/2+(3/40)*f 5 1 x-(3/40)*ε*f 4 2 x
    let D:=fun (f:ℕ→ℕ→ℝ→ℝ) x=>(3/10)*f 4 2 x
    let v:=fun x=>V F x-V S x
    let d:=fun x=>D F x-D S x
    Measurable v ∧ Measurable d ∧ ∀ j:ℕ,
    IntegrableOn (fun x=>|v x| *x^j) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),|v x| *x^j)≤(245/10^12)*((j.factorial:ℝ)/16^(j+1)) ∧
    IntegrableOn (fun x=>|d x| *x^j) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),|d x| *x^j)≤(88/10^14)*((j.factorial:ℝ)/16^(j+1)):=by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2⟩:=actual_shooting_root ep small
  refine ⟨r,rl,ru,rt,?_⟩;intro z
  refine ⟨p,hp,h0,h2,?_⟩
  have sm : ε≤1/100:=small.trans (by norm_num)
  obtain ⟨s,sl,su,st,hm⟩:=shock_series_true_all_degrees ep sm
  have same:=shot_root_unique ep (show 0≤r by linarith) (show 0≤s by linarith) rt st
  subst s
  have disk:=(whole_arg (show p∈closedBall centerP (shotR:ℝ) from (Metric.closedBall_subset_closedBall (by norm_num [shotR])) hp)).2.le
  have hz:=Complex.sq_norm z
  change ‖z‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at hz
  have cap:‖z‖≤101/100:=by
    nlinarith only [hz,Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity),sm,
      mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg z]
  exact shock_ritz_actual_residual ε z _ ep small (by change 49/100≤r/2;linarith) (by change r/2≤1;linarith) cap disk hm
end KS.Stability.ShotIntegerCertificate