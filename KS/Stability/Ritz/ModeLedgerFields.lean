import KS.Stability.Ritz.ModeLedgerPhysical
import KS.Stability.Ritz.ModeLedgerFinset
import KS.Stability.Ritz.FiniteCellFields

open Metric
namespace KS.Stability.RitzModeLedger
open RitzReadoutData

theorem physical_field_error {r ε : ℝ} (e0 : 0 ≤ ε) (eu : ε ≤ 1/10^19)
    (rl : 99/100 ≤ r) (ru : r ≤ 1) (rt : r^3+ε*r=1)
    {u : ℝ × ℝ} (hu : u ∈ closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (i : Fin 4096) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let field := fun A x => (ritzFiniteEval z (A ε z (shotArg u)) x).re
    ∃ b, RitzReadoutMode.price i.val sqrt b (RitzSector0.sample i.val)
      (RitzSector1.sample i.val) = true ∧ ∀ j,
      |(RitzReadoutMode.channel b j:ℝ)/shotScale -
        RitzFiniteFields.channel (i.val/128) (field RitzFiniteFields.t0)
          (field RitzFiniteFields.t1) (field RitzFiniteFields.wt) j| ≤
        (cap j:ℝ)/10^10 := by
  intro z field
  obtain ⟨b,ok,H⟩ := physical_sample_error e0 eu rl ru rt hu i
  refine ⟨b,ok,?_⟩
  intro j
  have K := H j
  rw [indexed_finset_sum (fun n k => (ShotIntBox.physicalCoefficients ε z (shotArg u) n k j * Complex.exp (-(ritzRate z n k)/128)^i.val).re),RitzFiniteFields.finite_channels] at K
  · exact K
  · change 0 ≤ r/2
    linarith

end KS.Stability.RitzModeLedger