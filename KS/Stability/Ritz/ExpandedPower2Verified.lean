import KS.Stability.Ritz.FastColumnEq
import KS.Stability.Ritz.ExpandedBase
import KS.Stability.Ritz.ExpandedPower1
import KS.Stability.Ritz.ExpandedPower2
namespace KS.Stability.RitzCauchyData
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem eqP2Row0 (k : Fin 1) : P2 0 k.val=cauchyColumn A P1 0 k.val := by
  rw [←fastColumn_eq]
  fin_cases k; decide +kernel
theorem eqP2Row1 (k : Fin 2) : P2 1 k.val=cauchyColumn A P1 1 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row2 (k : Fin 3) : P2 2 k.val=cauchyColumn A P1 2 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row3 (k : Fin 4) : P2 3 k.val=cauchyColumn A P1 3 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row4 (k : Fin 5) : P2 4 k.val=cauchyColumn A P1 4 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row5 (k : Fin 6) : P2 5 k.val=cauchyColumn A P1 5 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row6 (k : Fin 7) : P2 6 k.val=cauchyColumn A P1 6 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row7 (k : Fin 8) : P2 7 k.val=cauchyColumn A P1 7 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row8 (k : Fin 9) : P2 8 k.val=cauchyColumn A P1 8 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row9 (k : Fin 10) : P2 9 k.val=cauchyColumn A P1 9 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row10 (k : Fin 11) : P2 10 k.val=cauchyColumn A P1 10 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row11 (k : Fin 12) : P2 11 k.val=cauchyColumn A P1 11 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row12 (k : Fin 13) : P2 12 k.val=cauchyColumn A P1 12 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row13 (k : Fin 14) : P2 13 k.val=cauchyColumn A P1 13 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row14 (k : Fin 15) : P2 14 k.val=cauchyColumn A P1 14 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row15 (k : Fin 16) : P2 15 k.val=cauchyColumn A P1 15 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row16 (k : Fin 17) : P2 16 k.val=cauchyColumn A P1 16 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row17 (k : Fin 18) : P2 17 k.val=cauchyColumn A P1 17 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row18 (k : Fin 19) : P2 18 k.val=cauchyColumn A P1 18 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row19 (k : Fin 20) : P2 19 k.val=cauchyColumn A P1 19 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row20 (k : Fin 21) : P2 20 k.val=cauchyColumn A P1 20 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row21 (k : Fin 22) : P2 21 k.val=cauchyColumn A P1 21 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row22 (k : Fin 23) : P2 22 k.val=cauchyColumn A P1 22 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row23 (k : Fin 24) : P2 23 k.val=cauchyColumn A P1 23 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row24 (k : Fin 25) : P2 24 k.val=cauchyColumn A P1 24 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row25 (k : Fin 26) : P2 25 k.val=cauchyColumn A P1 25 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row26 (k : Fin 27) : P2 26 k.val=cauchyColumn A P1 26 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row27 (k : Fin 28) : P2 27 k.val=cauchyColumn A P1 27 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row28 (k : Fin 29) : P2 28 k.val=cauchyColumn A P1 28 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row29 (k : Fin 30) : P2 29 k.val=cauchyColumn A P1 29 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row30 (k : Fin 31) : P2 30 k.val=cauchyColumn A P1 30 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row31 (k : Fin 32) : P2 31 k.val=cauchyColumn A P1 31 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2Row32 (k : Fin 33) : P2 32 k.val=cauchyColumn A P1 32 k.val := by
  rw [←fastColumn_eq]
  fin_cases k <;> decide +kernel
theorem eqP2 (n k : ℕ) (hn : n≤32) (hk : k≤n) : P2 n k=cauchyColumn A P1 n k := by
  interval_cases n
  · exact eqP2Row0 ⟨k,by omega⟩
  · exact eqP2Row1 ⟨k,by omega⟩
  · exact eqP2Row2 ⟨k,by omega⟩
  · exact eqP2Row3 ⟨k,by omega⟩
  · exact eqP2Row4 ⟨k,by omega⟩
  · exact eqP2Row5 ⟨k,by omega⟩
  · exact eqP2Row6 ⟨k,by omega⟩
  · exact eqP2Row7 ⟨k,by omega⟩
  · exact eqP2Row8 ⟨k,by omega⟩
  · exact eqP2Row9 ⟨k,by omega⟩
  · exact eqP2Row10 ⟨k,by omega⟩
  · exact eqP2Row11 ⟨k,by omega⟩
  · exact eqP2Row12 ⟨k,by omega⟩
  · exact eqP2Row13 ⟨k,by omega⟩
  · exact eqP2Row14 ⟨k,by omega⟩
  · exact eqP2Row15 ⟨k,by omega⟩
  · exact eqP2Row16 ⟨k,by omega⟩
  · exact eqP2Row17 ⟨k,by omega⟩
  · exact eqP2Row18 ⟨k,by omega⟩
  · exact eqP2Row19 ⟨k,by omega⟩
  · exact eqP2Row20 ⟨k,by omega⟩
  · exact eqP2Row21 ⟨k,by omega⟩
  · exact eqP2Row22 ⟨k,by omega⟩
  · exact eqP2Row23 ⟨k,by omega⟩
  · exact eqP2Row24 ⟨k,by omega⟩
  · exact eqP2Row25 ⟨k,by omega⟩
  · exact eqP2Row26 ⟨k,by omega⟩
  · exact eqP2Row27 ⟨k,by omega⟩
  · exact eqP2Row28 ⟨k,by omega⟩
  · exact eqP2Row29 ⟨k,by omega⟩
  · exact eqP2Row30 ⟨k,by omega⟩
  · exact eqP2Row31 ⟨k,by omega⟩
  · exact eqP2Row32 ⟨k,by omega⟩

end KS.Stability.RitzCauchyData
