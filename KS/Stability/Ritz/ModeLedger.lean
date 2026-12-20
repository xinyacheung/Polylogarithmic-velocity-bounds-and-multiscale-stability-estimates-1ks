import KS.Stability.Ritz.ModeLedgerRows0
import KS.Stability.Ritz.ModeLedgerRows1
import KS.Stability.Ritz.ModeLedgerRows2
import KS.Stability.Ritz.ModeLedgerRows3
import KS.Stability.Ritz.ModeLedgerRows4
import KS.Stability.Ritz.ModeLedgerRows5
import KS.Stability.Ritz.ModeLedgerRows6
import KS.Stability.Ritz.ModeLedgerRows7

namespace KS.Stability.RitzModeLedger
set_option maxRecDepth 100000

def entries : List Entry := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7

theorem filtered : ((entries.filter keep).map toMode) = RitzReadoutData.modes := by
  simp only [entries,List.filter_append,List.map_append,filtered0,filtered1,filtered2,filtered3,filtered4,filtered5,filtered6,filtered7]
  rfl

theorem count : entries.length = 561 := by rfl
theorem retained_count : (entries.filter keep).length = 127 := by
  have h := congrArg List.length filtered
  rw [List.length_map] at h
  exact h.trans (by rfl)

theorem bill_append (xs ys : List Entry) (j : Fin 4) :
    bill (xs ++ ys) j = bill xs j + bill ys j := by simp [bill]

theorem exact_bill (j : Fin 4) : bill entries j = ![2513554242549865,1042050119561372,2511170907519402,4720499695074601] j := by
  simp only [entries,bill_append,bill0,bill1,bill2,bill3,bill4,bill5,bill6,bill7]
  fin_cases j <;> decide

def cap (j : Fin 4) : ℤ := ![26,11,26,48] j

theorem normalized_bill (j : Fin 4) : (bill entries j : ℝ) / shotScale ≤
    (cap j : ℝ) / 10^10 := by
  rw [exact_bill]; fin_cases j <;> norm_num [cap,shotScale,Matrix.cons_val_succ]

end KS.Stability.RitzModeLedger