import KS.Stability.Ritz.ModeLedgerContinuum
open MeasureTheory Set Metric
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields

theorem shooting_continuum {ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ),
    let U := fun y : ℝ => -1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n y).re
    let F := fun (q j : ℕ) (x : ℝ) => iteratedDeriv j (fun y => (U y)^q) x
    let V := fun x => -(3/40)*F 4 4 x-F 1 1 x/2+(3/40)*F 5 1 x-(3/40)*ε*F 4 2 x
    let D := fun x => (3/10)*F 4 2 x
    (∑' n,shockSpatialLayer ε z (shotArg p) 0 n 0).re=1 ∧
    (∑' n,shockSpatialLayer ε z (shotArg p) 2 n 0).re=0 ∧
    ∀ (odd : Bool) (g : ℝ → ℝ), Measurable g → MemLp g 2 ritzHalfMeasure →
      (0.38≤shockRitzFreeScalar V D odd ∧
        0.03*(∫ s,(g s)^2 ∂ritzHalfMeasure) ≤
          (∫ s,(1-3/20*(U s)^4)*(g s)^2 ∂ritzHalfMeasure)+schurValue V D g odd) := by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2,H⟩ := actual_shooting_high_modes ep small
  refine ⟨r,rl,ru,rt,?_⟩
  intro z
  refine ⟨p,hp,?_⟩
  intro U F V D
  refine ⟨h0,h2,?_⟩
  intro odd g gm gi
  obtain ⟨positive,raw⟩ := H g odd gm gi
  exact ⟨positive,continuum_at_argument ep small rl ru rt hp odd g gm gi (schurValue V D g odd) raw⟩

end KS.Stability.RitzModeLedger