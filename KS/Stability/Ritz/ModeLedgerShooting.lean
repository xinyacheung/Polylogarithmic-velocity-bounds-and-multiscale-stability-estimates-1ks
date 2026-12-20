import KS.Stability.Ritz.ModeLedgerActualProjected
import KS.Stability.Ritz.ModeLedgerMesh
import KS.Stability.Ritz.ModeLedgerMeasuredSchur

open MeasureTheory Set Metric
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields

theorem locally_integrable {g : ℝ → ℝ} (gi : MemLp g 2 ritzHalfMeasure) (x : ℝ) (hx : 0≤x) :
    IntervalIntegrable g volume 0 x := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
  have H := gi.mono_measure (Measure.restrict_mono (Ioc_subset_Ioi_self : Ioc (0:ℝ) x ⊆ Ioi 0) le_rfl)
  exact H.integrable (by norm_num)

theorem shooting_projected {ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ),
    let U := fun y : ℝ => -1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n y).re
    let F := fun (q j : ℕ) (x : ℝ) => iteratedDeriv j (fun y => (U y)^q) x
    let V := fun x => -(3/40)*F 4 4 x-F 1 1 x/2+(3/40)*F 5 1 x-(3/40)*ε*F 4 2 x
    let D := fun x => (3/10)*F 4 2 x
    let l := fun i => field z (wt ε z (shotArg p)) (gridPoint i+1/256)-1/125
    (∑' n,shockSpatialLayer ε z (shotArg p) 0 n 0).re=1 ∧
    (∑' n,shockSpatialLayer ε z (shotArg p) 2 n 0).re=0 ∧
    ∀ (odd : Bool) (f : ℕ → ℝ),
      (0.38≤shockRitzFreeScalar V D odd ∧
        -(0.000751:ℝ)*energy f ≤ (47/50)*diag l f+schurValue V D (projected f) odd) := by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2,H⟩ := actual_shooting_high_modes ep small
  refine ⟨r,rl,ru,rt,?_⟩
  intro z
  refine ⟨p,hp,?_⟩
  intro U F V D l
  refine ⟨h0,h2,?_⟩
  intro odd f
  have zp : 0<z.re := by change 0<r/2;linarith
  obtain ⟨gi,E⟩ := projected_norm f
  have ⟨positive,raw⟩ := H (projected f) odd (projected_measurable f) gi
  refine ⟨positive,?_⟩
  let v := field z (ritzPotentialModes ε z (shotArg p))
  let d := field z (ritzSecondModes ε z (shotArg p))
  change |schurValue V D (projected f) odd-schurValue v d (projected f) odd|≤_ at raw
  rw [E,schur_measured ε z (shotArg p) zp odd _ (projected_measurable f) gi (locally_integrable gi)] at raw
  have P := actual_projected ep small rl ru rt hp odd f
  change -(0.00075:ℝ)*energy f ≤ (47/50)*diag l f+
    measured _ _ (shockRitzFreeRow v d odd) (shockRitzFreeScalar v d odd) (projected f) at P
  linarith only [P,(abs_le.mp raw).1]

end KS.Stability.RitzModeLedger