import KS.Stability.ShockProfiles.SeriesTrueTail
open Set
namespace KS.Stability
/-- Fixed rational precision used only for the finite shooting enclosure.
All statements about the enclosed trajectory use real arithmetic. -/
def shockPrecision : ℚ := 10^24
def shockFloor (x : ℚ) : ℚ := (⌊shockPrecision*x⌋ : ℚ)/shockPrecision
def shockCeil (x : ℚ) : ℚ := (⌈shockPrecision*x⌉ : ℚ)/shockPrecision
structure ShockBall where
  mid : ℚ
  rad : ℚ
  deriving DecidableEq, Repr
namespace ShockBall
def Holds (a : ShockBall) (x : ℝ) : Prop := |x-(a.mid:ℝ)|≤(a.rad:ℝ)
def exactQ (q : ℚ) : ShockBall := ⟨q,0⟩
def pack (m e : ℚ) : ShockBall := ⟨shockFloor m,shockCeil (e+(m-shockFloor m))⟩
def add (a b : ShockBall) : ShockBall := ⟨a.mid+b.mid,a.rad+b.rad⟩
def neg (a : ShockBall) : ShockBall := ⟨-a.mid,a.rad⟩
def mul (a b : ShockBall) : ShockBall :=
  pack (a.mid*b.mid) ((abs a.mid)*b.rad+(abs b.mid)*a.rad+a.rad*b.rad)
def inv (a : ShockBall) : ShockBall :=
  pack a.mid⁻¹ (a.rad/((abs a.mid)*((abs a.mid)-a.rad)))
theorem holds_exact (q : ℚ) : (exactQ q).Holds (q:ℝ) := by simp [Holds,exactQ]
theorem holds_pack {m e : ℚ} {x : ℝ} (h : |x-(m:ℝ)|≤(e:ℝ)) : (pack m e).Holds x := by
  have P : 0<shockPrecision := by norm_num [shockPrecision]
  have lo : shockFloor m≤m := (div_le_iff₀ P).mpr (by rw [mul_comm];exact Int.floor_le _)
  have hi (y : ℚ) : y≤shockCeil y := (le_div_iff₀ P).mpr (by rw [mul_comm];exact Int.le_ceil _)
  have le' : (shockFloor m:ℝ)≤(m:ℝ) := by exact_mod_cast lo
  have rhs : (e:ℝ)+((m:ℝ)-(shockFloor m:ℝ))≤(shockCeil (e+(m-shockFloor m)):ℝ) := by exact_mod_cast hi (e+(m-shockFloor m))
  change |x-(shockFloor m:ℝ)|≤_
  apply le_trans _ rhs
  have H := abs_add_le (x-(m:ℝ)) ((m:ℝ)-(shockFloor m:ℝ))
  rw [sub_add_sub_cancel,abs_of_nonneg (sub_nonneg.mpr le')] at H
  linarith
theorem holds_add {a b : ShockBall} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x+y) := by
  dsimp only [Holds,add] at *;push_cast
  rw [show x+y-((a.mid:ℝ)+b.mid)=(x-a.mid)+(y-b.mid) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)
theorem holds_neg {a : ShockBall} {x : ℝ} (ha : a.Holds x) : a.neg.Holds (-x) := by
  dsimp only [Holds,neg] at *;push_cast;simpa only [neg_sub_neg,abs_sub_comm] using ha
theorem holds_mul {a b : ShockBall} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) := by
  apply holds_pack
  dsimp only [Holds] at ha hb
  push_cast
  have hA := (abs_nonneg _).trans ha
  have hB := (abs_nonneg _).trans hb
  have eq : x*y-(a.mid:ℝ)*b.mid=a.mid*(y-b.mid)+b.mid*(x-a.mid)+(x-a.mid)*(y-b.mid) := by ring
  rw [eq]
  apply (abs_add_le ..).trans
  apply add_le_add ((abs_add_le ..).trans ?_) ?_
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [abs_mul];exact mul_le_mul ha hb (abs_nonneg _) hA
theorem holds_inv {a : ShockBall} {x : ℝ} (ha : a.Holds x) (ok : a.rad<(abs a.mid)) : a.inv.Holds x⁻¹ := by
  apply holds_pack
  dsimp only [Holds] at ha
  have good : (a.rad:ℝ) < |(a.mid:ℝ)| := by exact_mod_cast ok
  have ra := (abs_nonneg _).trans ha
  have ap := ra.trans_lt good
  have near := abs_sub_abs_le_abs_sub (a.mid:ℝ) x
  rw [abs_sub_comm (a.mid:ℝ) x] at near
  have xp : |(a.mid:ℝ)| - (a.rad:ℝ)≤|x| := by linarith
  have xn := abs_pos.mp ((sub_pos.mpr good).trans_le xp)
  have an := abs_pos.mp ap
  push_cast
  have diff : x⁻¹-(a.mid:ℝ)⁻¹=((a.mid:ℝ)-x)/((a.mid:ℝ)*x) := by field_simp
  rw [diff,abs_div,abs_mul,abs_sub_comm (a.mid:ℝ) x]
  exact div_le_div₀ ra ha (mul_pos ap (sub_pos.mpr good)) (mul_le_mul_of_nonneg_left xp ap.le)
alias Holds.holds_add := holds_add
alias Holds.holds_mul := holds_mul
alias Holds.holds_neg := holds_neg
alias Holds.holds_inv := holds_inv
end ShockBall


end KS.Stability