import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.MomentRows4

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def block4 : List Entry :=
  row 16 dataOsc16 dataX16 dataY16 dataZ16 dataW16 ++
  row 17 dataOsc17 dataX17 dataY17 dataZ17 dataW17 ++
  row 18 dataOsc18 dataX18 dataY18 dataZ18 dataW18 ++
  row 19 dataOsc19 dataX19 dataY19 dataZ19 dataW19

theorem filtered4 :
    ((block4.filter keep).map toMode) = (RitzReadoutData.modes.drop 116).take 11 := by rfl

theorem bill4 (j : Fin 4) : bill block4 j =
    ![159397089466,975498829668,158682471230,2383582946125] j := by fin_cases j <;> decide

end KS.Stability.RitzModeLedger