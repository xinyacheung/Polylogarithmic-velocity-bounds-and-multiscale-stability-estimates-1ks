import KS.Stability.Ritz.ShockRitz32RowData
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
theorem checked4 (k : Fin 6) : rowCheck table e z 4 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked5 (k : Fin 7) : rowCheck table e z 5 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked6 (k : Fin 8) : rowCheck table e z 6 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked7 (k : Fin 9) : rowCheck table e z 7 k.val=true := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzSeriesRows
