import KS.Stability.Ritz.ShockRitz32RowData
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
theorem checked0 (k : Fin 2) : rowCheck table e z 0 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked1 (k : Fin 3) : rowCheck table e z 1 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked2 (k : Fin 4) : rowCheck table e z 2 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked3 (k : Fin 5) : rowCheck table e z 3 k.val=true := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzSeriesRows
