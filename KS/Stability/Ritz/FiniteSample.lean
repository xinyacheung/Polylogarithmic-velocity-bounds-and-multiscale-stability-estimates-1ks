import KS.Stability.Ritz.FiniteReceiver
namespace KS.Stability.RitzState
theorem rows_ofFn (rows : List RitzCell) (N : ℕ) (size : rows.length=N) :
    rows=List.ofFn (fun k : Fin N=>rows[k.val]?.getD default) := by
  apply List.ext_getElem
  · simp [size]
  · intro i hi hj;simp [hi]
end KS.Stability.RitzState
