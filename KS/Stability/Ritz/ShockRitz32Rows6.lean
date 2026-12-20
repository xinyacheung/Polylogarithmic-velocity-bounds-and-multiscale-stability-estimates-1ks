import KS.Stability.Ritz.ShockRitz32RowData
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
theorem checked24 (k : Fin 26) : rowCheck table e z 24 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked25 (k : Fin 27) : rowCheck table e z 25 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked26 (k : Fin 28) : rowCheck table e z 26 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked27 (k : Fin 29) : rowCheck table e z 27 k.val=true := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzSeriesRows
