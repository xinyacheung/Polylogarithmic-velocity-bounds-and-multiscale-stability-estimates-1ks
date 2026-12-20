import KS.Stability.Ritz.FastColumnEq
import KS.Stability.Ritz.ExpandedBase
import KS.Stability.Ritz.ExpandedPower3
import KS.Stability.Ritz.ExpandedPower4
namespace KS.Stability.RitzCauchyData
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem eqP4Row0 (k : Fin 1) : P4 0 k.val=cauchyColumn A P3 0 k.val := by
  rw [←fastColumn_eq]
  fin_cases k; decide +kernel
theorem eqP4Row1 (k : Fin 2) : P4 1 k.val=cauchyColumn A P3 1 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row2 (k : Fin 3) : P4 2 k.val=cauchyColumn A P3 2 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row3 (k : Fin 4) : P4 3 k.val=cauchyColumn A P3 3 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row4 (k : Fin 5) : P4 4 k.val=cauchyColumn A P3 4 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row5 (k : Fin 6) : P4 5 k.val=cauchyColumn A P3 5 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row6 (k : Fin 7) : P4 6 k.val=cauchyColumn A P3 6 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row7 (k : Fin 8) : P4 7 k.val=cauchyColumn A P3 7 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row8 (k : Fin 9) : P4 8 k.val=cauchyColumn A P3 8 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row9 (k : Fin 10) : P4 9 k.val=cauchyColumn A P3 9 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row10 (k : Fin 11) : P4 10 k.val=cauchyColumn A P3 10 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row11 (k : Fin 12) : P4 11 k.val=cauchyColumn A P3 11 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row12 (k : Fin 13) : P4 12 k.val=cauchyColumn A P3 12 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row13 (k : Fin 14) : P4 13 k.val=cauchyColumn A P3 13 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row14 (k : Fin 15) : P4 14 k.val=cauchyColumn A P3 14 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row15 (k : Fin 16) : P4 15 k.val=cauchyColumn A P3 15 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row16 (k : Fin 17) : P4 16 k.val=cauchyColumn A P3 16 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row17 (k : Fin 18) : P4 17 k.val=cauchyColumn A P3 17 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row18 (k : Fin 19) : P4 18 k.val=cauchyColumn A P3 18 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row19 (k : Fin 20) : P4 19 k.val=cauchyColumn A P3 19 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row20 (k : Fin 21) : P4 20 k.val=cauchyColumn A P3 20 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row21 (k : Fin 22) : P4 21 k.val=cauchyColumn A P3 21 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row22 (k : Fin 23) : P4 22 k.val=cauchyColumn A P3 22 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row23 (k : Fin 24) : P4 23 k.val=cauchyColumn A P3 23 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row24 (k : Fin 25) : P4 24 k.val=cauchyColumn A P3 24 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row25 (k : Fin 26) : P4 25 k.val=cauchyColumn A P3 25 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row26 (k : Fin 27) : P4 26 k.val=cauchyColumn A P3 26 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row27 (k : Fin 28) : P4 27 k.val=cauchyColumn A P3 27 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row28 (k : Fin 29) : P4 28 k.val=cauchyColumn A P3 28 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row29 (k : Fin 30) : P4 29 k.val=cauchyColumn A P3 29 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row30 (k : Fin 31) : P4 30 k.val=cauchyColumn A P3 30 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row31 (k : Fin 32) : P4 31 k.val=cauchyColumn A P3 31 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4Row32 (k : Fin 33) : P4 32 k.val=cauchyColumn A P3 32 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP4 (n k : ℕ) (hn : n≤32) (hk : k≤n) : P4 n k=cauchyColumn A P3 n k := by
  interval_cases n
  · exact eqP4Row0 ⟨k,by omega⟩
  · exact eqP4Row1 ⟨k,by omega⟩
  · exact eqP4Row2 ⟨k,by omega⟩
  · exact eqP4Row3 ⟨k,by omega⟩
  · exact eqP4Row4 ⟨k,by omega⟩
  · exact eqP4Row5 ⟨k,by omega⟩
  · exact eqP4Row6 ⟨k,by omega⟩
  · exact eqP4Row7 ⟨k,by omega⟩
  · exact eqP4Row8 ⟨k,by omega⟩
  · exact eqP4Row9 ⟨k,by omega⟩
  · exact eqP4Row10 ⟨k,by omega⟩
  · exact eqP4Row11 ⟨k,by omega⟩
  · exact eqP4Row12 ⟨k,by omega⟩
  · exact eqP4Row13 ⟨k,by omega⟩
  · exact eqP4Row14 ⟨k,by omega⟩
  · exact eqP4Row15 ⟨k,by omega⟩
  · exact eqP4Row16 ⟨k,by omega⟩
  · exact eqP4Row17 ⟨k,by omega⟩
  · exact eqP4Row18 ⟨k,by omega⟩
  · exact eqP4Row19 ⟨k,by omega⟩
  · exact eqP4Row20 ⟨k,by omega⟩
  · exact eqP4Row21 ⟨k,by omega⟩
  · exact eqP4Row22 ⟨k,by omega⟩
  · exact eqP4Row23 ⟨k,by omega⟩
  · exact eqP4Row24 ⟨k,by omega⟩
  · exact eqP4Row25 ⟨k,by omega⟩
  · exact eqP4Row26 ⟨k,by omega⟩
  · exact eqP4Row27 ⟨k,by omega⟩
  · exact eqP4Row28 ⟨k,by omega⟩
  · exact eqP4Row29 ⟨k,by omega⟩
  · exact eqP4Row30 ⟨k,by omega⟩
  · exact eqP4Row31 ⟨k,by omega⟩
  · exact eqP4Row32 ⟨k,by omega⟩

end KS.Stability.RitzCauchyData
