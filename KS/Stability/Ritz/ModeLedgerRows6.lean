import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.MomentRows6

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def block6 : List Entry :=
  row 24 dataOsc24 dataX24 dataY24 dataZ24 dataW24 ++
  row 25 dataOsc25 dataX25 dataY25 dataZ25 dataW25 ++
  row 26 dataOsc26 dataX26 dataY26 dataZ26 dataW26 ++
  row 27 dataOsc27 dataX27 dataY27 dataZ27 dataW27

theorem filtered6 :
    ((block6.filter keep).map toMode) = (RitzReadoutData.modes.drop 127).take 0 := by rfl

theorem bill6 (j : Fin 4) : bill block6 j =
    ![1234088,3665549,1539112,1143475] j := by fin_cases j <;> decide

end KS.Stability.RitzModeLedger