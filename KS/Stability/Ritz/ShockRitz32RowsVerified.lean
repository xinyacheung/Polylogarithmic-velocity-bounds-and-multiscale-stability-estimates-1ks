import KS.Stability.Ritz.ShockRitz32Rows0
import KS.Stability.Ritz.ShockRitz32Rows1
import KS.Stability.Ritz.ShockRitz32Rows2
import KS.Stability.Ritz.ShockRitz32Rows3
import KS.Stability.Ritz.ShockRitz32Rows4
import KS.Stability.Ritz.ShockRitz32Rows5
import KS.Stability.Ritz.ShockRitz32Rows6
import KS.Stability.Ritz.ShockRitz32Rows7
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
theorem enclosed {ε : ℝ} {v : ℂ} (he : e.Holds ε) (hz : z.Holds v) :
    ∀ n<32,∀ k : Fin (n+2),(table n k.val).Holds (shockCoefficients ε v n k) := by
  apply holds_checked_table he hz
  intro n hn k
  interval_cases n
  · exact checked0 k
  · exact checked1 k
  · exact checked2 k
  · exact checked3 k
  · exact checked4 k
  · exact checked5 k
  · exact checked6 k
  · exact checked7 k
  · exact checked8 k
  · exact checked9 k
  · exact checked10 k
  · exact checked11 k
  · exact checked12 k
  · exact checked13 k
  · exact checked14 k
  · exact checked15 k
  · exact checked16 k
  · exact checked17 k
  · exact checked18 k
  · exact checked19 k
  · exact checked20 k
  · exact checked21 k
  · exact checked22 k
  · exact checked23 k
  · exact checked24 k
  · exact checked25 k
  · exact checked26 k
  · exact checked27 k
  · exact checked28 k
  · exact checked29 k
  · exact checked30 k
  · exact checked31 k

end KS.Stability.RitzSeriesRows
