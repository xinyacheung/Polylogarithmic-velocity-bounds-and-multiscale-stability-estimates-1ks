import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.MomentRows1

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def block1 : List Entry :=
  row 4 dataOsc4 dataX4 dataY4 dataZ4 dataW4 ++
  row 5 dataOsc5 dataX5 dataY5 dataZ5 dataW5 ++
  row 6 dataOsc6 dataX6 dataY6 dataZ6 dataW6 ++
  row 7 dataOsc7 dataX7 dataY7 dataZ7 dataW7

theorem filtered1 :
    ((block1.filter keep).map toMode) = (RitzReadoutData.modes.drop 10).take 26 := by rfl

theorem bill1 (j : Fin 4) : bill block1 j =
    ![1165480183775902,582737524830509,1163731636608934,1928905540088789] j := by fin_cases j <;> decide

end KS.Stability.RitzModeLedger