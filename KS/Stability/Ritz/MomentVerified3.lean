import KS.Stability.Ritz.MomentRows3
namespace KS.Stability.RitzMomentRows
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem row12 (k : Fin 13) : dataOsc12 k.val=ritzOsc 12 k.val ∧ dataW12 k.val=ritzW 12 k.val ∧ validMoments 12 k.val (quot12 k.val)=true ∧ dataX12 k.val=ritzX (quot12 k.val) 12 k.val ∧ dataY12 k.val=ritzY (quot12 k.val) 12 k.val ∧ dataZ12 k.val=ritzZ (quot12 k.val) 12 k.val := by
  fin_cases k <;> decide +kernel
theorem row13 (k : Fin 14) : dataOsc13 k.val=ritzOsc 13 k.val ∧ dataW13 k.val=ritzW 13 k.val ∧ validMoments 13 k.val (quot13 k.val)=true ∧ dataX13 k.val=ritzX (quot13 k.val) 13 k.val ∧ dataY13 k.val=ritzY (quot13 k.val) 13 k.val ∧ dataZ13 k.val=ritzZ (quot13 k.val) 13 k.val := by
  fin_cases k <;> decide +kernel
theorem row14 (k : Fin 15) : dataOsc14 k.val=ritzOsc 14 k.val ∧ dataW14 k.val=ritzW 14 k.val ∧ validMoments 14 k.val (quot14 k.val)=true ∧ dataX14 k.val=ritzX (quot14 k.val) 14 k.val ∧ dataY14 k.val=ritzY (quot14 k.val) 14 k.val ∧ dataZ14 k.val=ritzZ (quot14 k.val) 14 k.val := by
  fin_cases k <;> decide +kernel
theorem row15 (k : Fin 16) : dataOsc15 k.val=ritzOsc 15 k.val ∧ dataW15 k.val=ritzW 15 k.val ∧ validMoments 15 k.val (quot15 k.val)=true ∧ dataX15 k.val=ritzX (quot15 k.val) 15 k.val ∧ dataY15 k.val=ritzY (quot15 k.val) 15 k.val ∧ dataZ15 k.val=ritzZ (quot15 k.val) 15 k.val := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzMomentRows
