import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.MomentRows5

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def block5 : List Entry :=
  row 20 dataOsc20 dataX20 dataY20 dataZ20 dataW20 ++
  row 21 dataOsc21 dataX21 dataY21 dataZ21 dataW21 ++
  row 22 dataOsc22 dataX22 dataY22 dataZ22 dataW22 ++
  row 23 dataOsc23 dataX23 dataY23 dataZ23 dataW23

theorem filtered5 :
    ((block5.filter keep).map toMode) = (RitzReadoutData.modes.drop 127).take 0 := by rfl

theorem bill5 (j : Fin 4) : bill block5 j =
    ![690956440,4471088680,686722664,9514786451] j := by fin_cases j <;> decide

end KS.Stability.RitzModeLedger