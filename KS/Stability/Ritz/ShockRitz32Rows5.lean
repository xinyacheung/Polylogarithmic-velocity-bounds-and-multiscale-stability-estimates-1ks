import KS.Stability.Ritz.ShockRitz32RowData
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
theorem checked20 (k : Fin 22) : rowCheck table e z 20 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked21 (k : Fin 23) : rowCheck table e z 21 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked22 (k : Fin 24) : rowCheck table e z 22 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked23 (k : Fin 25) : rowCheck table e z 23 k.val=true := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzSeriesRows
