import KS.Stability.Ritz.ModeLedgerProjected
import KS.Stability.Ritz.ActualHighModes

open MeasureTheory Metric
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields

theorem actual_projected {r ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19)
    (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {p : ℝ×ℝ} (hp : p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (odd : Bool) (f : ℕ → ℝ) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let A := fun m => field z (m ε z (shotArg p))
    let V := A ritzPotentialModes
    let D := A ritzSecondModes
    let l := fun i => A wt (gridPoint i+1/256)-1/125
    (-(0.00075:ℝ)*energy f ≤ (47/50)*diag l f +
      measured (A t0) (A t1) (shockRitzFreeRow V D odd)
        (shockRitzFreeScalar V D odd) (projected f)) := by
  intro z A V D l
  have zp : 0<z.re := by change 0<r/2;linarith
  have cont (m : RitzCoeffs) : Continuous (field z m) := by
    unfold field ritzFiniteEval;fun_prop
  have cb : Continuous (shockRitzFreeRow V D odd) := by
    rw [show shockRitzFreeRow V D odd = (fun x => if odd then A t0 x+x*A t1 x else A t1 x) from
      funext (fun x => finite_rank_fields ε z (shotArg p) zp x odd)]
    cases odd <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact cont _
    · exact (cont _).add (continuous_id.mul (cont _))
  have C := measured_projected (A t0) (A t1) (A wt) (shockRitzFreeRow V D odd)
    (cont _) (cont _) cb (shockRitzFreeScalar V D odd) f
  rw [C,←add_sub_assoc]
  exact actual_integral_form ep small rl ru rt hp odd f

end KS.Stability.RitzModeLedger