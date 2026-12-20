import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.MomentRows0

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def block0 : List Entry :=
  row 0 dataOsc0 dataX0 dataY0 dataZ0 dataW0 ++
  row 1 dataOsc1 dataX1 dataY1 dataZ1 dataW1 ++
  row 2 dataOsc2 dataX2 dataY2 dataZ2 dataW2 ++
  row 3 dataOsc3 dataX3 dataY3 dataZ3 dataW3

theorem filtered0 :
    ((block0.filter keep).map toMode) = (RitzReadoutData.modes.drop 0).take 10 := by rfl

theorem bill0 (j : Fin 4) : bill block0 j =
    ![1334237879215494,446383709905415,1333658660755699,2771269453108763] j := by fin_cases j <;> decide

end KS.Stability.RitzModeLedger