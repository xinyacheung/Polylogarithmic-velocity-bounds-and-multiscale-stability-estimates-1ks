import KS.Stability.ShockProfiles.ShootingIntegerBall
open Complex
namespace KS.Stability
structure ShotIntBox where
  re : ShotIntBall
  im : ShotIntBall
  deriving DecidableEq, Repr
namespace ShotIntBox
def Holds (A : ShotIntBox) (z : ℂ) := A.re.Holds z.re ∧ A.im.Holds z.im
def whole (i : ℤ) : ShotIntBox := ⟨.whole i,.whole 0⟩
def add (a b : ShotIntBox) : ShotIntBox := ⟨a.re.add b.re,a.im.add b.im⟩
def neg (a : ShotIntBox) : ShotIntBox := ⟨a.re.neg,a.im.neg⟩
def conj (a : ShotIntBox) : ShotIntBox := ⟨a.re,a.im.neg⟩
def mul (a b : ShotIntBox) : ShotIntBox :=
  ⟨(a.re.mul b.re).add (a.im.mul b.im).neg,(a.re.mul b.im).add (a.im.mul b.re)⟩
def point (a : ShotIntBox) : ShotIntBox := ⟨⟨a.re.mid,0⟩,⟨a.im.mid,0⟩⟩
noncomputable def center (a : ShotIntBox) : ℂ :=
  ⟨(a.re.mid:ℝ)/shotScale,(a.im.mid:ℝ)/shotScale⟩
theorem holds_whole (i : ℤ) : (whole i).Holds (i:ℂ) := by
  simpa [Holds,whole] using And.intro (ShotIntBall.holds_whole i) (ShotIntBall.holds_whole 0)
theorem holds_add {a b : ShotIntBox} {z w : ℂ} (ha : a.Holds z) (hb : b.Holds w) :
    (a.add b).Holds (z+w) := ⟨ShotIntBall.holds_add ha.1 hb.1,ShotIntBall.holds_add ha.2 hb.2⟩
theorem holds_neg {a : ShotIntBox} {z : ℂ} (ha : a.Holds z) : a.neg.Holds (-z) :=
  ⟨ShotIntBall.holds_neg ha.1,ShotIntBall.holds_neg ha.2⟩
theorem holds_conj {a : ShotIntBox} {z : ℂ} (ha : a.Holds z) : a.conj.Holds (star z) :=
  ⟨ha.1,ShotIntBall.holds_neg ha.2⟩
theorem holds_mul {a b : ShotIntBox} {z w : ℂ} (ha : a.Holds z) (hb : b.Holds w) :
    (a.mul b).Holds (z*w) := by
  simpa only [Holds,mul,Complex.mul_re,Complex.mul_im,sub_eq_add_neg] using And.intro
    (ShotIntBall.holds_add (ShotIntBall.holds_mul ha.1 hb.1) (ShotIntBall.holds_neg (ShotIntBall.holds_mul ha.2 hb.2)))
    (ShotIntBall.holds_add (ShotIntBall.holds_mul ha.1 hb.2) (ShotIntBall.holds_mul ha.2 hb.1))
theorem holds_point (a : ShotIntBox) : a.point.Holds a.center := by
  have P : (shotScale:ℝ)≠0 := by norm_num [shotScale]
  constructor <;> simp [point,center,ShotIntBall.Holds] <;> field_simp [P] <;> ring
def upper (a : ShotIntBox) := abs a.re.mid+a.re.rad+abs a.im.mid+a.im.rad
def lower (a : ShotIntBox) := max (abs a.re.mid-a.re.rad) (abs a.im.mid-a.im.rad)
theorem ball_abs {a : ShotIntBall} {x : ℝ} (ha : a.Holds x) :
    ((abs a.mid-a.rad:ℤ):ℝ)≤(shotScale:ℝ)*|x| ∧ (shotScale:ℝ)*|x|≤((abs a.mid+a.rad:ℤ):ℝ) := by
  let P : ℝ:=shotScale
  have pp : 0≤P := by norm_num [P,shotScale]
  change |P*x-(a.mid:ℝ)|≤a.rad at ha
  have B := abs_abs_sub_abs_le_abs_sub (P*x) (a.mid:ℝ)
  rw [abs_mul,abs_of_nonneg pp] at B
  have K:=abs_le.mp (B.trans ha)
  push_cast;constructor <;> linarith
theorem norm_bounds {a : ShotIntBox} {z : ℂ} (ha : a.Holds z) :
    (a.lower:ℝ)≤(shotScale:ℝ)*‖z‖ ∧ (shotScale:ℝ)*‖z‖≤(a.upper:ℝ) := by
  have P : (0:ℝ)≤shotScale := by norm_num [shotScale]
  obtain ⟨l,r⟩:=ball_abs ha.1
  obtain ⟨s,t⟩:=ball_abs ha.2
  push_cast at l s
  constructor
  · dsimp [lower];push_cast;exact max_le (l.trans (mul_le_mul_of_nonneg_left (abs_re_le_norm _) P))
      (s.trans (mul_le_mul_of_nonneg_left (abs_im_le_norm _) P))
  · have H:=mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im z) P
    dsimp [upper];push_cast at *;linarith

end ShotIntBox
end KS.Stability