import KS.Stability.Ritz.MomentRows4
namespace KS.Stability.RitzMomentRows
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem row16 (k : Fin 17) : dataOsc16 k.val=ritzOsc 16 k.val ∧ dataW16 k.val=ritzW 16 k.val ∧ validMoments 16 k.val (quot16 k.val)=true ∧ dataX16 k.val=ritzX (quot16 k.val) 16 k.val ∧ dataY16 k.val=ritzY (quot16 k.val) 16 k.val ∧ dataZ16 k.val=ritzZ (quot16 k.val) 16 k.val := by
  fin_cases k <;> decide +kernel
theorem row17 (k : Fin 18) : dataOsc17 k.val=ritzOsc 17 k.val ∧ dataW17 k.val=ritzW 17 k.val ∧ validMoments 17 k.val (quot17 k.val)=true ∧ dataX17 k.val=ritzX (quot17 k.val) 17 k.val ∧ dataY17 k.val=ritzY (quot17 k.val) 17 k.val ∧ dataZ17 k.val=ritzZ (quot17 k.val) 17 k.val := by
  fin_cases k <;> decide +kernel
theorem row18 (k : Fin 19) : dataOsc18 k.val=ritzOsc 18 k.val ∧ dataW18 k.val=ritzW 18 k.val ∧ validMoments 18 k.val (quot18 k.val)=true ∧ dataX18 k.val=ritzX (quot18 k.val) 18 k.val ∧ dataY18 k.val=ritzY (quot18 k.val) 18 k.val ∧ dataZ18 k.val=ritzZ (quot18 k.val) 18 k.val := by
  fin_cases k <;> decide +kernel
theorem row19 (k : Fin 20) : dataOsc19 k.val=ritzOsc 19 k.val ∧ dataW19 k.val=ritzW 19 k.val ∧ validMoments 19 k.val (quot19 k.val)=true ∧ dataX19 k.val=ritzX (quot19 k.val) 19 k.val ∧ dataY19 k.val=ritzY (quot19 k.val) 19 k.val ∧ dataZ19 k.val=ritzZ (quot19 k.val) 19 k.val := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzMomentRows
