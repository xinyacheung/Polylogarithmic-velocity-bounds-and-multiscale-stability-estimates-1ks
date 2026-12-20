import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.MomentRows2

namespace KS.Stability.RitzModeLedger
open RitzMomentRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def block2 : List Entry :=
  row 8 dataOsc8 dataX8 dataY8 dataZ8 dataW8 ++
  row 9 dataOsc9 dataX9 dataY9 dataZ9 dataW9 ++
  row 10 dataOsc10 dataX10 dataY10 dataZ10 dataW10 ++
  row 11 dataOsc11 dataX11 dataY11 dataZ11 dataW11

theorem filtered2 :
    ((block2.filter keep).map toMode) = (RitzReadoutData.modes.drop 36).take 42 := by rfl

theorem bill2 (j : Fin 4) : bill block2 j =
    ![13485321487038,10824758804466,13431344246810,15759959239360] j := by fin_cases j <;> decide

end KS.Stability.RitzModeLedger