import KS.Stability.Ritz.ExpandedBase
import KS.Stability.Ritz.ExpandedPower1
namespace KS.Stability.RitzCauchyData
open ShotIntBox
set_option maxHeartbeats 15000000
set_option maxRecDepth 200000
theorem eqP1Row0 (k : Fin 1) : P1 0 k.val=cauchyColumn A baseColumn 0 k.val := by
  fin_cases k; decide +kernel
theorem eqP1Row1 (k : Fin 2) : P1 1 k.val=cauchyColumn A baseColumn 1 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row2 (k : Fin 3) : P1 2 k.val=cauchyColumn A baseColumn 2 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row3 (k : Fin 4) : P1 3 k.val=cauchyColumn A baseColumn 3 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row4 (k : Fin 5) : P1 4 k.val=cauchyColumn A baseColumn 4 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row5 (k : Fin 6) : P1 5 k.val=cauchyColumn A baseColumn 5 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row6 (k : Fin 7) : P1 6 k.val=cauchyColumn A baseColumn 6 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row7 (k : Fin 8) : P1 7 k.val=cauchyColumn A baseColumn 7 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row8 (k : Fin 9) : P1 8 k.val=cauchyColumn A baseColumn 8 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row9 (k : Fin 10) : P1 9 k.val=cauchyColumn A baseColumn 9 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row10 (k : Fin 11) : P1 10 k.val=cauchyColumn A baseColumn 10 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row11 (k : Fin 12) : P1 11 k.val=cauchyColumn A baseColumn 11 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row12 (k : Fin 13) : P1 12 k.val=cauchyColumn A baseColumn 12 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row13 (k : Fin 14) : P1 13 k.val=cauchyColumn A baseColumn 13 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row14 (k : Fin 15) : P1 14 k.val=cauchyColumn A baseColumn 14 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row15 (k : Fin 16) : P1 15 k.val=cauchyColumn A baseColumn 15 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row16 (k : Fin 17) : P1 16 k.val=cauchyColumn A baseColumn 16 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row17 (k : Fin 18) : P1 17 k.val=cauchyColumn A baseColumn 17 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row18 (k : Fin 19) : P1 18 k.val=cauchyColumn A baseColumn 18 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row19 (k : Fin 20) : P1 19 k.val=cauchyColumn A baseColumn 19 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row20 (k : Fin 21) : P1 20 k.val=cauchyColumn A baseColumn 20 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row21 (k : Fin 22) : P1 21 k.val=cauchyColumn A baseColumn 21 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row22 (k : Fin 23) : P1 22 k.val=cauchyColumn A baseColumn 22 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row23 (k : Fin 24) : P1 23 k.val=cauchyColumn A baseColumn 23 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row24 (k : Fin 25) : P1 24 k.val=cauchyColumn A baseColumn 24 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row25 (k : Fin 26) : P1 25 k.val=cauchyColumn A baseColumn 25 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row26 (k : Fin 27) : P1 26 k.val=cauchyColumn A baseColumn 26 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row27 (k : Fin 28) : P1 27 k.val=cauchyColumn A baseColumn 27 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row28 (k : Fin 29) : P1 28 k.val=cauchyColumn A baseColumn 28 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row29 (k : Fin 30) : P1 29 k.val=cauchyColumn A baseColumn 29 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row30 (k : Fin 31) : P1 30 k.val=cauchyColumn A baseColumn 30 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row31 (k : Fin 32) : P1 31 k.val=cauchyColumn A baseColumn 31 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1Row32 (k : Fin 33) : P1 32 k.val=cauchyColumn A baseColumn 32 k.val := by
  fin_cases k <;> decide +kernel
theorem eqP1 (n k : ℕ) (hn : n≤32) (hk : k≤n) : P1 n k=cauchyColumn A baseColumn n k := by
  interval_cases n
  · exact eqP1Row0 ⟨k,by omega⟩
  · exact eqP1Row1 ⟨k,by omega⟩
  · exact eqP1Row2 ⟨k,by omega⟩
  · exact eqP1Row3 ⟨k,by omega⟩
  · exact eqP1Row4 ⟨k,by omega⟩
  · exact eqP1Row5 ⟨k,by omega⟩
  · exact eqP1Row6 ⟨k,by omega⟩
  · exact eqP1Row7 ⟨k,by omega⟩
  · exact eqP1Row8 ⟨k,by omega⟩
  · exact eqP1Row9 ⟨k,by omega⟩
  · exact eqP1Row10 ⟨k,by omega⟩
  · exact eqP1Row11 ⟨k,by omega⟩
  · exact eqP1Row12 ⟨k,by omega⟩
  · exact eqP1Row13 ⟨k,by omega⟩
  · exact eqP1Row14 ⟨k,by omega⟩
  · exact eqP1Row15 ⟨k,by omega⟩
  · exact eqP1Row16 ⟨k,by omega⟩
  · exact eqP1Row17 ⟨k,by omega⟩
  · exact eqP1Row18 ⟨k,by omega⟩
  · exact eqP1Row19 ⟨k,by omega⟩
  · exact eqP1Row20 ⟨k,by omega⟩
  · exact eqP1Row21 ⟨k,by omega⟩
  · exact eqP1Row22 ⟨k,by omega⟩
  · exact eqP1Row23 ⟨k,by omega⟩
  · exact eqP1Row24 ⟨k,by omega⟩
  · exact eqP1Row25 ⟨k,by omega⟩
  · exact eqP1Row26 ⟨k,by omega⟩
  · exact eqP1Row27 ⟨k,by omega⟩
  · exact eqP1Row28 ⟨k,by omega⟩
  · exact eqP1Row29 ⟨k,by omega⟩
  · exact eqP1Row30 ⟨k,by omega⟩
  · exact eqP1Row31 ⟨k,by omega⟩
  · exact eqP1Row32 ⟨k,by omega⟩

end KS.Stability.RitzCauchyData
