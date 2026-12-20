import KS.Stability.Ritz.IntegerTaylor
import KS.Stability.ShockProfiles.ShootingIntegerRows
open Complex Finset
namespace KS.Stability.ShotIntBox
def exp25 (a : ShotIntBox) := widenUnit (finSum 25 fun k=>term a k.val)
def moment25 (a : ShotIntBox) (j : ℕ) :=
  widenUnit (finSum 25 fun k=>scale (term a k.val) 1 (k.val+j+1))
theorem exp25_holds {a : ShotIntBox} {z : ℂ} (ha : a.Holds z) (cap : ‖z‖≤13/50) :
    (exp25 a).Holds (Complex.exp z) := by
  apply widenUnit_holds (u:=ritzTaylor z 25)
  · unfold ritzTaylor;rw [←Fin.sum_univ_eq_sum_range]
    exact holds_finSum _ _ _ (fun k=>term_holds ha k.val)
  · rw [show (shotScale:ℝ)=(10:ℝ)^24 by norm_num [shotScale]]
    exact ritz_exp_25 cap
theorem moment25_holds {a : ShotIntBox} {z : ℂ} (ha : a.Holds z) (cap : ‖z‖≤13/50) (j : ℕ) :
    (moment25 a j).Holds (∫ t : ℝ in 0..1,(t:ℂ)^j*Complex.exp (z*t)) := by
  apply widenUnit_holds (u:=∑ m∈range 25,(z^m/(m.factorial:ℂ))/((j+m:ℕ)+1))
  · rw [←Fin.sum_univ_eq_sum_range];apply holds_finSum;intro k
    convert scale_holds (term_holds ha k.val) 1 ((k.val:ℤ)+j+1) (by omega) using 1; push_cast; ring
  · rw [show (shotScale:ℝ)=(10:ℝ)^24 by norm_num [shotScale]]
    exact ritz_cell_moment_enclosed cap j


end KS.Stability.ShotIntBox
