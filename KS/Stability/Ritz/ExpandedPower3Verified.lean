import KS.Stability.Ritz.FastColumnEq
import KS.Stability.Ritz.ExpandedBase
import KS.Stability.Ritz.ExpandedPower2
import KS.Stability.Ritz.ExpandedPower3
namespace KS.Stability.RitzCauchyData
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem eqP3Row0 (k : Fin 1) : P3 0 k.val=cauchyColumn A P2 0 k.val := by
  rw [←fastColumn_eq]
  fin_cases k; decide +kernel
theorem eqP3Row1 (k : Fin 2) : P3 1 k.val=cauchyColumn A P2 1 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row2 (k : Fin 3) : P3 2 k.val=cauchyColumn A P2 2 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row3 (k : Fin 4) : P3 3 k.val=cauchyColumn A P2 3 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row4 (k : Fin 5) : P3 4 k.val=cauchyColumn A P2 4 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row5 (k : Fin 6) : P3 5 k.val=cauchyColumn A P2 5 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row6 (k : Fin 7) : P3 6 k.val=cauchyColumn A P2 6 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row7 (k : Fin 8) : P3 7 k.val=cauchyColumn A P2 7 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row8 (k : Fin 9) : P3 8 k.val=cauchyColumn A P2 8 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row9 (k : Fin 10) : P3 9 k.val=cauchyColumn A P2 9 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row10 (k : Fin 11) : P3 10 k.val=cauchyColumn A P2 10 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row11 (k : Fin 12) : P3 11 k.val=cauchyColumn A P2 11 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row12 (k : Fin 13) : P3 12 k.val=cauchyColumn A P2 12 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row13 (k : Fin 14) : P3 13 k.val=cauchyColumn A P2 13 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row14 (k : Fin 15) : P3 14 k.val=cauchyColumn A P2 14 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row15 (k : Fin 16) : P3 15 k.val=cauchyColumn A P2 15 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row16 (k : Fin 17) : P3 16 k.val=cauchyColumn A P2 16 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row17 (k : Fin 18) : P3 17 k.val=cauchyColumn A P2 17 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row18 (k : Fin 19) : P3 18 k.val=cauchyColumn A P2 18 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row19 (k : Fin 20) : P3 19 k.val=cauchyColumn A P2 19 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row20 (k : Fin 21) : P3 20 k.val=cauchyColumn A P2 20 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row21 (k : Fin 22) : P3 21 k.val=cauchyColumn A P2 21 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row22 (k : Fin 23) : P3 22 k.val=cauchyColumn A P2 22 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row23 (k : Fin 24) : P3 23 k.val=cauchyColumn A P2 23 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row24 (k : Fin 25) : P3 24 k.val=cauchyColumn A P2 24 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row25 (k : Fin 26) : P3 25 k.val=cauchyColumn A P2 25 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row26 (k : Fin 27) : P3 26 k.val=cauchyColumn A P2 26 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row27 (k : Fin 28) : P3 27 k.val=cauchyColumn A P2 27 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row28 (k : Fin 29) : P3 28 k.val=cauchyColumn A P2 28 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row29 (k : Fin 30) : P3 29 k.val=cauchyColumn A P2 29 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row30 (k : Fin 31) : P3 30 k.val=cauchyColumn A P2 30 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row31 (k : Fin 32) : P3 31 k.val=cauchyColumn A P2 31 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3Row32 (k : Fin 33) : P3 32 k.val=cauchyColumn A P2 32 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP3 (n k : ℕ) (hn : n≤32) (hk : k≤n) : P3 n k=cauchyColumn A P2 n k := by
  interval_cases n
  · exact eqP3Row0 ⟨k,by omega⟩
  · exact eqP3Row1 ⟨k,by omega⟩
  · exact eqP3Row2 ⟨k,by omega⟩
  · exact eqP3Row3 ⟨k,by omega⟩
  · exact eqP3Row4 ⟨k,by omega⟩
  · exact eqP3Row5 ⟨k,by omega⟩
  · exact eqP3Row6 ⟨k,by omega⟩
  · exact eqP3Row7 ⟨k,by omega⟩
  · exact eqP3Row8 ⟨k,by omega⟩
  · exact eqP3Row9 ⟨k,by omega⟩
  · exact eqP3Row10 ⟨k,by omega⟩
  · exact eqP3Row11 ⟨k,by omega⟩
  · exact eqP3Row12 ⟨k,by omega⟩
  · exact eqP3Row13 ⟨k,by omega⟩
  · exact eqP3Row14 ⟨k,by omega⟩
  · exact eqP3Row15 ⟨k,by omega⟩
  · exact eqP3Row16 ⟨k,by omega⟩
  · exact eqP3Row17 ⟨k,by omega⟩
  · exact eqP3Row18 ⟨k,by omega⟩
  · exact eqP3Row19 ⟨k,by omega⟩
  · exact eqP3Row20 ⟨k,by omega⟩
  · exact eqP3Row21 ⟨k,by omega⟩
  · exact eqP3Row22 ⟨k,by omega⟩
  · exact eqP3Row23 ⟨k,by omega⟩
  · exact eqP3Row24 ⟨k,by omega⟩
  · exact eqP3Row25 ⟨k,by omega⟩
  · exact eqP3Row26 ⟨k,by omega⟩
  · exact eqP3Row27 ⟨k,by omega⟩
  · exact eqP3Row28 ⟨k,by omega⟩
  · exact eqP3Row29 ⟨k,by omega⟩
  · exact eqP3Row30 ⟨k,by omega⟩
  · exact eqP3Row31 ⟨k,by omega⟩
  · exact eqP3Row32 ⟨k,by omega⟩

end KS.Stability.RitzCauchyData
