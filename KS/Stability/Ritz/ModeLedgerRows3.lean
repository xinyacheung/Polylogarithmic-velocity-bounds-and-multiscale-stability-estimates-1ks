import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.MomentRows3

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def block3 : List Entry :=
  row 12 dataOsc12 dataX12 dataY12 dataZ12 dataW12 ++
  row 13 dataOsc13 dataX13 dataY13 dataZ13 dataW13 ++
  row 14 dataOsc14 dataX14 dataY14 dataZ14 dataW14 ++
  row 15 dataOsc15 dataX15 dataY15 dataZ15 dataW15

theorem filtered3 :
    ((block3.filter keep).map toMode) = (RitzReadoutData.modes.drop 78).take 38 := by rfl

theorem bill3 (j : Fin 4) : bill block3 j =
    ![190766037482,1124143566325,189891993149,2171643070649] j := by fin_cases j <;> decide

end KS.Stability.RitzModeLedger