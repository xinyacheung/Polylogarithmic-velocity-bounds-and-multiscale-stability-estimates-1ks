import KS.Stability.Ritz.ModeLedgerStoredSample
import KS.Stability.Ritz.FiniteMomentOutput

open Complex Metric
namespace KS.Stability.RitzModeLedger
open RitzReadoutData

theorem physical_sample_error {r ε : ℝ} (e0 : 0 ≤ ε) (eu : ε ≤ 1/10^19)
    (rl : 99/100 ≤ r) (ru : r ≤ 1) (rt : r^3+ε*r=1)
    {u : ℝ × ℝ} (hu : u ∈ closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (i : Fin 4096) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let phase := fun n k => Complex.exp (-(ritzRate z n k)/128)
    let coeff := ShotIntBox.physicalCoefficients ε z (shotArg u)
    ∃ b, RitzReadoutMode.price i.val sqrt b (RitzSector0.sample i.val)
      (RitzSector1.sample i.val) = true ∧ ∀ j,
      |(RitzReadoutMode.channel b j:ℝ)/shotScale -
        (entries.map (fun a => (coeff a.n a.k j * (phase a.n a.k)^i.val).re)).sum| ≤
        (cap j:ℝ)/10^10 := by
  intro z phase coeff
  apply sampled_from_stored i phase coeff
  intro n hn k
  obtain ⟨ho,hr,hc⟩ := ShotIntBox.ritz_stored_physical_cells
    e0 eu rl ru rt hu n hn k i.val
  exact ⟨ho,hr,fun j => (hc j).1⟩

end KS.Stability.RitzModeLedger