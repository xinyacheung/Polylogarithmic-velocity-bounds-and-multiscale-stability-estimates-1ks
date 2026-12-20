import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.MomentRows7

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def block7 : List Entry :=
  row 28 dataOsc28 dataX28 dataY28 dataZ28 dataW28 ++
  row 29 dataOsc29 dataX29 dataY29 dataZ29 dataW29 ++
  row 30 dataOsc30 dataX30 dataY30 dataZ30 dataW30 ++
  row 31 dataOsc31 dataX31 dataY31 dataZ31 dataW31 ++
  row 32 dataOsc32 dataX32 dataY32 dataZ32 dataW32

theorem filtered7 :
    ((block7.filter keep).map toMode) = (RitzReadoutData.modes.drop 127).take 0 := by rfl

theorem bill7 (j : Fin 4) : bill block7 j =
    ![2753955,8870760,3181804,690989] j := by fin_cases j <;> decide

end KS.Stability.RitzModeLedger