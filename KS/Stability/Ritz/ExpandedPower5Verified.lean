import KS.Stability.Ritz.FastColumnEq
import KS.Stability.Ritz.ExpandedBase
import KS.Stability.Ritz.ExpandedPower4
import KS.Stability.Ritz.ExpandedPower5
namespace KS.Stability.RitzCauchyData
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem eqP5Row0 (k : Fin 1) : P5 0 k.val=cauchyColumn A P4 0 k.val := by
  rw [←fastColumn_eq]
  fin_cases k; decide +kernel
theorem eqP5Row1 (k : Fin 2) : P5 1 k.val=cauchyColumn A P4 1 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row2 (k : Fin 3) : P5 2 k.val=cauchyColumn A P4 2 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row3 (k : Fin 4) : P5 3 k.val=cauchyColumn A P4 3 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row4 (k : Fin 5) : P5 4 k.val=cauchyColumn A P4 4 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row5 (k : Fin 6) : P5 5 k.val=cauchyColumn A P4 5 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row6 (k : Fin 7) : P5 6 k.val=cauchyColumn A P4 6 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row7 (k : Fin 8) : P5 7 k.val=cauchyColumn A P4 7 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row8 (k : Fin 9) : P5 8 k.val=cauchyColumn A P4 8 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row9 (k : Fin 10) : P5 9 k.val=cauchyColumn A P4 9 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row10 (k : Fin 11) : P5 10 k.val=cauchyColumn A P4 10 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row11 (k : Fin 12) : P5 11 k.val=cauchyColumn A P4 11 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row12 (k : Fin 13) : P5 12 k.val=cauchyColumn A P4 12 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row13 (k : Fin 14) : P5 13 k.val=cauchyColumn A P4 13 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row14 (k : Fin 15) : P5 14 k.val=cauchyColumn A P4 14 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row15 (k : Fin 16) : P5 15 k.val=cauchyColumn A P4 15 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row16 (k : Fin 17) : P5 16 k.val=cauchyColumn A P4 16 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row17 (k : Fin 18) : P5 17 k.val=cauchyColumn A P4 17 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row18 (k : Fin 19) : P5 18 k.val=cauchyColumn A P4 18 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row19 (k : Fin 20) : P5 19 k.val=cauchyColumn A P4 19 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row20 (k : Fin 21) : P5 20 k.val=cauchyColumn A P4 20 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row21 (k : Fin 22) : P5 21 k.val=cauchyColumn A P4 21 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row22 (k : Fin 23) : P5 22 k.val=cauchyColumn A P4 22 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row23 (k : Fin 24) : P5 23 k.val=cauchyColumn A P4 23 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row24 (k : Fin 25) : P5 24 k.val=cauchyColumn A P4 24 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row25 (k : Fin 26) : P5 25 k.val=cauchyColumn A P4 25 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row26 (k : Fin 27) : P5 26 k.val=cauchyColumn A P4 26 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row27 (k : Fin 28) : P5 27 k.val=cauchyColumn A P4 27 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row28 (k : Fin 29) : P5 28 k.val=cauchyColumn A P4 28 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row29 (k : Fin 30) : P5 29 k.val=cauchyColumn A P4 29 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row30 (k : Fin 31) : P5 30 k.val=cauchyColumn A P4 30 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row31 (k : Fin 32) : P5 31 k.val=cauchyColumn A P4 31 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5Row32 (k : Fin 33) : P5 32 k.val=cauchyColumn A P4 32 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP5 (n k : ℕ) (hn : n≤32) (hk : k≤n) : P5 n k=cauchyColumn A P4 n k := by
  interval_cases n
  · exact eqP5Row0 ⟨k,by omega⟩
  · exact eqP5Row1 ⟨k,by omega⟩
  · exact eqP5Row2 ⟨k,by omega⟩
  · exact eqP5Row3 ⟨k,by omega⟩
  · exact eqP5Row4 ⟨k,by omega⟩
  · exact eqP5Row5 ⟨k,by omega⟩
  · exact eqP5Row6 ⟨k,by omega⟩
  · exact eqP5Row7 ⟨k,by omega⟩
  · exact eqP5Row8 ⟨k,by omega⟩
  · exact eqP5Row9 ⟨k,by omega⟩
  · exact eqP5Row10 ⟨k,by omega⟩
  · exact eqP5Row11 ⟨k,by omega⟩
  · exact eqP5Row12 ⟨k,by omega⟩
  · exact eqP5Row13 ⟨k,by omega⟩
  · exact eqP5Row14 ⟨k,by omega⟩
  · exact eqP5Row15 ⟨k,by omega⟩
  · exact eqP5Row16 ⟨k,by omega⟩
  · exact eqP5Row17 ⟨k,by omega⟩
  · exact eqP5Row18 ⟨k,by omega⟩
  · exact eqP5Row19 ⟨k,by omega⟩
  · exact eqP5Row20 ⟨k,by omega⟩
  · exact eqP5Row21 ⟨k,by omega⟩
  · exact eqP5Row22 ⟨k,by omega⟩
  · exact eqP5Row23 ⟨k,by omega⟩
  · exact eqP5Row24 ⟨k,by omega⟩
  · exact eqP5Row25 ⟨k,by omega⟩
  · exact eqP5Row26 ⟨k,by omega⟩
  · exact eqP5Row27 ⟨k,by omega⟩
  · exact eqP5Row28 ⟨k,by omega⟩
  · exact eqP5Row29 ⟨k,by omega⟩
  · exact eqP5Row30 ⟨k,by omega⟩
  · exact eqP5Row31 ⟨k,by omega⟩
  · exact eqP5Row32 ⟨k,by omega⟩

end KS.Stability.RitzCauchyData
