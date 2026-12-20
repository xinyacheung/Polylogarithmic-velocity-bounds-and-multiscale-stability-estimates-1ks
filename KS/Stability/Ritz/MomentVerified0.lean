import KS.Stability.Ritz.MomentRows0
namespace KS.Stability.RitzMomentRows
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem row0 (k : Fin 1) : dataOsc0 k.val=ritzOsc 0 k.val ∧ dataW0 k.val=ritzW 0 k.val ∧ dataX0 k.val=whole 0 ∧ dataY0 k.val=whole 0 ∧ dataZ0 k.val=whole 0 := by
  fin_cases k; decide +kernel
theorem row1 (k : Fin 2) : dataOsc1 k.val=ritzOsc 1 k.val ∧ dataW1 k.val=ritzW 1 k.val ∧ validMoments 1 k.val (quot1 k.val)=true ∧ dataX1 k.val=ritzX (quot1 k.val) 1 k.val ∧ dataY1 k.val=ritzY (quot1 k.val) 1 k.val ∧ dataZ1 k.val=ritzZ (quot1 k.val) 1 k.val := by
  fin_cases k <;> decide +kernel
theorem row2 (k : Fin 3) : dataOsc2 k.val=ritzOsc 2 k.val ∧ dataW2 k.val=ritzW 2 k.val ∧ validMoments 2 k.val (quot2 k.val)=true ∧ dataX2 k.val=ritzX (quot2 k.val) 2 k.val ∧ dataY2 k.val=ritzY (quot2 k.val) 2 k.val ∧ dataZ2 k.val=ritzZ (quot2 k.val) 2 k.val := by
  fin_cases k <;> decide +kernel
theorem row3 (k : Fin 4) : dataOsc3 k.val=ritzOsc 3 k.val ∧ dataW3 k.val=ritzW 3 k.val ∧ validMoments 3 k.val (quot3 k.val)=true ∧ dataX3 k.val=ritzX (quot3 k.val) 3 k.val ∧ dataY3 k.val=ritzY (quot3 k.val) 3 k.val ∧ dataZ3 k.val=ritzZ (quot3 k.val) 3 k.val := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzMomentRows
