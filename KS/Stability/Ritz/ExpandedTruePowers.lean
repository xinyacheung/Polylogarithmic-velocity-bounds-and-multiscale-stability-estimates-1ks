import KS.Stability.Ritz.ExpandedBaseVerified
import KS.Stability.Ritz.ExpandedPower1Verified
import KS.Stability.Ritz.ExpandedPower2Verified
import KS.Stability.Ritz.ExpandedPower3Verified
import KS.Stability.Ritz.ExpandedPower4Verified
import KS.Stability.Ritz.ExpandedPower5Verified
import KS.Stability.Ritz.ShockRitz32RowsVerified
namespace KS.Stability.RitzCauchyData
open ShotIntBox ShotIntegerCertificate
def powers : ℕ→Table
  | 0 => baseColumn
  | 1 => P1
  | 2 => P2
  | 3 => P3
  | 4 => P4
  | 5 => P5
  | _ => fun _ _=>whole 0
theorem actual_power_boxes {ε r : ℝ} (ep : 0≤ε) (eu : ε≤1/10^19) (rl : 99/100≤r) (ru : r≤1)
    (root : r^3+ε*r=1) {u : ℝ×ℝ} (hu : u∈Metric.closedBall centerP (1/10^10:ℝ)) :
    let v : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∀ p≤5,∀ n≤32,∀ k≤n,(powers p n k).Holds (ritzBinPower (ritzSeriesEntry ε v (shotArg u)) p n k) := by
  intro v
  obtain ⟨he,hz⟩:=parameters ep eu rl ru root
  have H:=RitzSeriesRows.enclosed he hz
  apply finite_power_enclosure _ A powers
  · intro n hn k hk;rw [eqA n k hn hk]
    exact rowEntry_holds (ritz_tight_arg hu) H n hn k
  · intro n hn k hk;rfl
  · intro p hp n hn k hk
    interval_cases p
    · exact eqP1 n k hn hk
    · exact eqP2 n k hn hk
    · exact eqP3 n k hn hk
    · exact eqP4 n k hn hk
    · exact eqP5 n k hn hk
end KS.Stability.RitzCauchyData
