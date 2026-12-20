import KS.Stability.Ritz.IntegerScale
import KS.Stability.Ritz.ExpEnclosure
import KS.Stability.Ritz.CellMoments
open Complex Finset
namespace KS.Stability.ShotIntBox
def scale (a : ShotIntBox) (n q : ℤ) := mk (a.re.rationalScale n q) (a.im.rationalScale n q)
theorem scale_holds {a : ShotIntBox} {z : ℂ} (ha : a.Holds z) (n q : ℤ) (hq : 0<q) :
    (scale a n q).Holds ((n:ℂ)*z/q) := by
  have eq : (n:ℂ)*z/q=(((n:ℝ)/q:ℝ):ℂ)*z := by push_cast;ring
  rw [eq]
  constructor
  · have H:=ShotIntBall.rationalScale_holds ha.1 n q hq
    simpa [scale,Complex.mul_re,div_mul_eq_mul_div] using H
  · have H:=ShotIntBall.rationalScale_holds ha.2 n q hq
    simpa [scale,Complex.mul_im,div_mul_eq_mul_div] using H
def widenUnit (a : ShotIntBox) : ShotIntBox := ⟨⟨a.re.mid,a.re.rad+1⟩,⟨a.im.mid,a.im.rad+1⟩⟩
theorem widenUnit_holds {a : ShotIntBox} {u z : ℂ} (ha : a.Holds u) (err : ‖z-u‖≤1/(shotScale:ℝ)) :
    a.widenUnit.Holds z := by
  have P : (0:ℝ)<shotScale := by exact_mod_cast shot_scale_pos
  have pay {u z : ℝ} {a : ShotIntBall} (h : a.Holds u) (D : |z-u|≤1/(shotScale:ℝ)) :
      |(shotScale:ℝ)*z-a.mid|≤(a.rad:ℝ)+1 := by
    have le:=(le_div_iff₀ P).mp D
    change |(shotScale:ℝ)*u-a.mid|≤a.rad at h
    rw [abs_le] at h ⊢
    have pm:=mul_le_mul_of_nonneg_right (le_abs_self (z-u)) P.le
    have nm:=mul_le_mul_of_nonneg_right (neg_le_abs (z-u)) P.le
    constructor <;> nlinarith
  constructor
  · simpa [widenUnit,ShotIntBall.Holds] using pay ha.1 ((Complex.abs_re_le_norm (z-u)).trans err)
  · simpa [widenUnit,ShotIntBall.Holds] using pay ha.2 ((Complex.abs_im_le_norm (z-u)).trans err)
def term (a : ShotIntBox) : ℕ→ShotIntBox
  | 0 => whole 1
  | n+1 => scale ((term a n).mul a) 1 (n+1)
theorem term_holds {a : ShotIntBox} {z : ℂ} (ha : a.Holds z) (k : ℕ) :
    (term a k).Holds (z^k/(k.factorial:ℂ)) := by
  induction k with
  | zero => simpa [term] using holds_whole 1
  | succ k ih =>
    have H:=scale_holds (holds_mul ih ha) 1 (k+1) (by omega)
    convert H using 1 <;> push_cast <;> simp [term,pow_succ,Nat.factorial_succ,div_eq_mul_inv,mul_inv_rev]; ring

end KS.Stability.ShotIntBox
