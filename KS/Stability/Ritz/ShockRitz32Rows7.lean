import KS.Stability.Ritz.ShockRitz32RowData
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
theorem checked28 (k : Fin 30) : rowCheck table e z 28 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked29 (k : Fin 31) : rowCheck table e z 29 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked30 (k : Fin 32) : rowCheck table e z 30 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked31 (k : Fin 33) : rowCheck table e z 31 k.val=true := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzSeriesRows
