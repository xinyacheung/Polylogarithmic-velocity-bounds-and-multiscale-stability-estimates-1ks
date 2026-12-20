import KS.Stability.Ritz.MomentRows6
namespace KS.Stability.RitzMomentRows
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem row24 (k : Fin 25) : dataOsc24 k.val=ritzOsc 24 k.val ∧ dataW24 k.val=ritzW 24 k.val ∧ validMoments 24 k.val (quot24 k.val)=true ∧ dataX24 k.val=ritzX (quot24 k.val) 24 k.val ∧ dataY24 k.val=ritzY (quot24 k.val) 24 k.val ∧ dataZ24 k.val=ritzZ (quot24 k.val) 24 k.val := by
  fin_cases k <;> decide +kernel
theorem row25 (k : Fin 26) : dataOsc25 k.val=ritzOsc 25 k.val ∧ dataW25 k.val=ritzW 25 k.val ∧ validMoments 25 k.val (quot25 k.val)=true ∧ dataX25 k.val=ritzX (quot25 k.val) 25 k.val ∧ dataY25 k.val=ritzY (quot25 k.val) 25 k.val ∧ dataZ25 k.val=ritzZ (quot25 k.val) 25 k.val := by
  fin_cases k <;> decide +kernel
theorem row26 (k : Fin 27) : dataOsc26 k.val=ritzOsc 26 k.val ∧ dataW26 k.val=ritzW 26 k.val ∧ validMoments 26 k.val (quot26 k.val)=true ∧ dataX26 k.val=ritzX (quot26 k.val) 26 k.val ∧ dataY26 k.val=ritzY (quot26 k.val) 26 k.val ∧ dataZ26 k.val=ritzZ (quot26 k.val) 26 k.val := by
  fin_cases k <;> decide +kernel
theorem row27 (k : Fin 28) : dataOsc27 k.val=ritzOsc 27 k.val ∧ dataW27 k.val=ritzW 27 k.val ∧ validMoments 27 k.val (quot27 k.val)=true ∧ dataX27 k.val=ritzX (quot27 k.val) 27 k.val ∧ dataY27 k.val=ritzY (quot27 k.val) 27 k.val ∧ dataZ27 k.val=ritzZ (quot27 k.val) 27 k.val := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzMomentRows
