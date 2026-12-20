import KS.Stability.Ritz.MomentRows1
namespace KS.Stability.RitzMomentRows
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem row4 (k : Fin 5) : dataOsc4 k.val=ritzOsc 4 k.val ∧ dataW4 k.val=ritzW 4 k.val ∧ validMoments 4 k.val (quot4 k.val)=true ∧ dataX4 k.val=ritzX (quot4 k.val) 4 k.val ∧ dataY4 k.val=ritzY (quot4 k.val) 4 k.val ∧ dataZ4 k.val=ritzZ (quot4 k.val) 4 k.val := by
  fin_cases k <;> decide +kernel
theorem row5 (k : Fin 6) : dataOsc5 k.val=ritzOsc 5 k.val ∧ dataW5 k.val=ritzW 5 k.val ∧ validMoments 5 k.val (quot5 k.val)=true ∧ dataX5 k.val=ritzX (quot5 k.val) 5 k.val ∧ dataY5 k.val=ritzY (quot5 k.val) 5 k.val ∧ dataZ5 k.val=ritzZ (quot5 k.val) 5 k.val := by
  fin_cases k <;> decide +kernel
theorem row6 (k : Fin 7) : dataOsc6 k.val=ritzOsc 6 k.val ∧ dataW6 k.val=ritzW 6 k.val ∧ validMoments 6 k.val (quot6 k.val)=true ∧ dataX6 k.val=ritzX (quot6 k.val) 6 k.val ∧ dataY6 k.val=ritzY (quot6 k.val) 6 k.val ∧ dataZ6 k.val=ritzZ (quot6 k.val) 6 k.val := by
  fin_cases k <;> decide +kernel
theorem row7 (k : Fin 8) : dataOsc7 k.val=ritzOsc 7 k.val ∧ dataW7 k.val=ritzW 7 k.val ∧ validMoments 7 k.val (quot7 k.val)=true ∧ dataX7 k.val=ritzX (quot7 k.val) 7 k.val ∧ dataY7 k.val=ritzY (quot7 k.val) 7 k.val ∧ dataZ7 k.val=ritzZ (quot7 k.val) 7 k.val := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzMomentRows
