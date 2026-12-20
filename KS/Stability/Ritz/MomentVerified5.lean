import KS.Stability.Ritz.MomentRows5
namespace KS.Stability.RitzMomentRows
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem row20 (k : Fin 21) : dataOsc20 k.val=ritzOsc 20 k.val ∧ dataW20 k.val=ritzW 20 k.val ∧ validMoments 20 k.val (quot20 k.val)=true ∧ dataX20 k.val=ritzX (quot20 k.val) 20 k.val ∧ dataY20 k.val=ritzY (quot20 k.val) 20 k.val ∧ dataZ20 k.val=ritzZ (quot20 k.val) 20 k.val := by
  fin_cases k <;> decide +kernel
theorem row21 (k : Fin 22) : dataOsc21 k.val=ritzOsc 21 k.val ∧ dataW21 k.val=ritzW 21 k.val ∧ validMoments 21 k.val (quot21 k.val)=true ∧ dataX21 k.val=ritzX (quot21 k.val) 21 k.val ∧ dataY21 k.val=ritzY (quot21 k.val) 21 k.val ∧ dataZ21 k.val=ritzZ (quot21 k.val) 21 k.val := by
  fin_cases k <;> decide +kernel
theorem row22 (k : Fin 23) : dataOsc22 k.val=ritzOsc 22 k.val ∧ dataW22 k.val=ritzW 22 k.val ∧ validMoments 22 k.val (quot22 k.val)=true ∧ dataX22 k.val=ritzX (quot22 k.val) 22 k.val ∧ dataY22 k.val=ritzY (quot22 k.val) 22 k.val ∧ dataZ22 k.val=ritzZ (quot22 k.val) 22 k.val := by
  fin_cases k <;> decide +kernel
theorem row23 (k : Fin 24) : dataOsc23 k.val=ritzOsc 23 k.val ∧ dataW23 k.val=ritzW 23 k.val ∧ validMoments 23 k.val (quot23 k.val)=true ∧ dataX23 k.val=ritzX (quot23 k.val) 23 k.val ∧ dataY23 k.val=ritzY (quot23 k.val) 23 k.val ∧ dataZ23 k.val=ritzZ (quot23 k.val) 23 k.val := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzMomentRows
