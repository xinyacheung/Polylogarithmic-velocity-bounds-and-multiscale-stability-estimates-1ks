import KS.Stability.Ritz.MomentRows2
namespace KS.Stability.RitzMomentRows
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem row8 (k : Fin 9) : dataOsc8 k.val=ritzOsc 8 k.val ∧ dataW8 k.val=ritzW 8 k.val ∧ validMoments 8 k.val (quot8 k.val)=true ∧ dataX8 k.val=ritzX (quot8 k.val) 8 k.val ∧ dataY8 k.val=ritzY (quot8 k.val) 8 k.val ∧ dataZ8 k.val=ritzZ (quot8 k.val) 8 k.val := by
  fin_cases k <;> decide +kernel
theorem row9 (k : Fin 10) : dataOsc9 k.val=ritzOsc 9 k.val ∧ dataW9 k.val=ritzW 9 k.val ∧ validMoments 9 k.val (quot9 k.val)=true ∧ dataX9 k.val=ritzX (quot9 k.val) 9 k.val ∧ dataY9 k.val=ritzY (quot9 k.val) 9 k.val ∧ dataZ9 k.val=ritzZ (quot9 k.val) 9 k.val := by
  fin_cases k <;> decide +kernel
theorem row10 (k : Fin 11) : dataOsc10 k.val=ritzOsc 10 k.val ∧ dataW10 k.val=ritzW 10 k.val ∧ validMoments 10 k.val (quot10 k.val)=true ∧ dataX10 k.val=ritzX (quot10 k.val) 10 k.val ∧ dataY10 k.val=ritzY (quot10 k.val) 10 k.val ∧ dataZ10 k.val=ritzZ (quot10 k.val) 10 k.val := by
  fin_cases k <;> decide +kernel
theorem row11 (k : Fin 12) : dataOsc11 k.val=ritzOsc 11 k.val ∧ dataW11 k.val=ritzW 11 k.val ∧ validMoments 11 k.val (quot11 k.val)=true ∧ dataX11 k.val=ritzX (quot11 k.val) 11 k.val ∧ dataY11 k.val=ritzY (quot11 k.val) 11 k.val ∧ dataZ11 k.val=ritzZ (quot11 k.val) 11 k.val := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzMomentRows
