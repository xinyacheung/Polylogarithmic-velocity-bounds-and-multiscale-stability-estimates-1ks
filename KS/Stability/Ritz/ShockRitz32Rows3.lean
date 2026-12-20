import KS.Stability.Ritz.ShockRitz32RowData
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
theorem checked12 (k : Fin 14) : rowCheck table e z 12 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked13 (k : Fin 15) : rowCheck table e z 13 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked14 (k : Fin 16) : rowCheck table e z 14 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked15 (k : Fin 17) : rowCheck table e z 15 k.val=true := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzSeriesRows
