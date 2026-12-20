import KS.Stability.Ritz.Block
namespace KS.Stability.RitzState
theorem join_scan (c : ℤ) (i j : ℕ) (l r : List RitzCell) (s m t : RitzState)
    (idx : i+l.length=j) (hr : scan c j r s=some m) (hl : scan c i l m=some t) :
    scan c i (l++r) s=some t := by
  rw [scan_append,idx,hr]
  exact hl
end KS.Stability.RitzState
