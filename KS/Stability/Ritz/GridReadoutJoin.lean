import KS.Stability.Ritz.GridReadoutLaws
namespace KS.Stability.RitzReadoutMode
theorem join_at (m : List RitzReadoutMode) (r : ℤ) (i j : ℕ) (l t a b : List RitzCell)
    (start mid stop : List RitzPhase) (idx : i+l.length=j)
    (left : Checked m r i l a start mid) (right : Checked m r j t b mid stop) :
    Checked m r i (l++t) (a++b) start stop := join_checked left (idx.symm ▸ right)
end KS.Stability.RitzReadoutMode
