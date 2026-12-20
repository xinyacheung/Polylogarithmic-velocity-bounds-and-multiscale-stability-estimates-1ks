import KS.Stability.Ritz.ShockRitz32RowData
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
theorem checked8 (k : Fin 10) : rowCheck table e z 8 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked9 (k : Fin 11) : rowCheck table e z 9 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked10 (k : Fin 12) : rowCheck table e z 10 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked11 (k : Fin 13) : rowCheck table e z 11 k.val=true := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzSeriesRows
