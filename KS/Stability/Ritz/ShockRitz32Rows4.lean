import KS.Stability.Ritz.ShockRitz32RowData
namespace KS.Stability.RitzSeriesRows
open ShotIntBox
open ShotIntegerCertificate (e z)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
theorem checked16 (k : Fin 18) : rowCheck table e z 16 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked17 (k : Fin 19) : rowCheck table e z 17 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked18 (k : Fin 20) : rowCheck table e z 18 k.val=true := by
  fin_cases k <;> decide +kernel
theorem checked19 (k : Fin 21) : rowCheck table e z 19 k.val=true := by
  fin_cases k <;> decide +kernel

end KS.Stability.RitzSeriesRows
