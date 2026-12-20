import KS.Stability.ShockProfiles.ShootingDomain
namespace KS.Stability
def shotScale : ℤ := 10^24
theorem shot_scale_pos : (0:ℤ)<shotScale := by norm_num [shotScale]
structure ShotIntBall where
  mid : ℤ
  rad : ℤ
  deriving DecidableEq, Repr
namespace ShotIntBall
def Holds (a : ShotIntBall) (x : ℝ) : Prop := |(shotScale:ℝ)*x-(a.mid:ℝ)|≤a.rad
def whole (i : ℤ) : ShotIntBall := ⟨i*shotScale,0⟩
def add (a b : ShotIntBall) : ShotIntBall := ⟨a.mid+b.mid,a.rad+b.rad⟩
def neg (a : ShotIntBall) : ShotIntBall := ⟨-a.mid,a.rad⟩
def mul (a b : ShotIntBall) : ShotIntBall :=
  ⟨a.mid*b.mid/shotScale,(abs a.mid*b.rad+abs b.mid*a.rad+a.rad*b.rad)/shotScale+2⟩
theorem holds_whole (i : ℤ) : (whole i).Holds (i:ℝ) := by simp [whole,Holds,mul_comm]
theorem holds_add {a b : ShotIntBall} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x+y) := by
  dsimp only [Holds,add] at *;push_cast
  rw [show (shotScale:ℝ)*(x+y)-(a.mid+b.mid)=((shotScale:ℝ)*x-a.mid)+(shotScale*y-b.mid) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)
theorem holds_neg {a : ShotIntBall} {x : ℝ} (ha : a.Holds x) : a.neg.Holds (-x) := by
  change |(shotScale:ℝ)*(-x)-((-a.mid:ℤ):ℝ)|≤a.rad
  rw [Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm];exact ha
theorem round_down (q : ℤ) : ((q/shotScale:ℤ):ℝ)*(shotScale:ℝ)≤q ∧
    (q:ℝ)≤((q/shotScale:ℤ):ℝ)*shotScale+shotScale := by
  have P:=shot_scale_pos
  have H:=Int.emod_add_mul_ediv q shotScale
  have R:=Int.emod_nonneg q P.ne'
  have U:=Int.emod_lt_of_pos q P
  constructor <;> exact_mod_cast (by first
    | exact (show q/shotScale*shotScale≤q by nlinarith only [H,R])
    | exact (show q≤q/shotScale*shotScale+shotScale by nlinarith only [H,U]) )
theorem holds_mul {a b : ShotIntBall} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) := by
  let P : ℝ := shotScale
  have Pp : 0<P := by dsimp only [P];exact_mod_cast shot_scale_pos
  let X := P*x-a.mid
  let Y := P*y-b.mid
  have A : |X|≤(a.rad:ℝ) := ha
  have B : |Y|≤(b.rad:ℝ) := hb
  let q := abs a.mid*b.rad+abs b.mid*a.rad+a.rad*b.rad
  have error : |P*(P*(x*y))-(a.mid:ℝ)*b.mid| ≤ (q:ℝ) := by
    have id : P*(P*(x*y))-(a.mid:ℝ)*b.mid = (a.mid:ℝ)*Y+(b.mid:ℝ)*X+X*Y := by dsimp [X,Y];ring
    rw [id];apply (abs_add_le ..).trans
    apply (add_le_add_left (abs_add_le ..) _).trans
    simp only [abs_mul]
    dsimp [q];push_cast
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left B (abs_nonneg _))
      (mul_le_mul_of_nonneg_left A (abs_nonneg _))) (mul_le_mul A B (abs_nonneg _) ((abs_nonneg _).trans A))
  have C:=round_down (a.mid*b.mid)
  have D:=(round_down q).2
  push_cast at C
  have hround : |(a.mid:ℝ)*b.mid-((a.mid*b.mid/shotScale:ℤ):ℝ)*P|≤P :=
    abs_le.mpr ⟨by linarith only [C.1,Pp],by linarith only [C.2]⟩
  have H := (abs_add_le (P*(P*(x*y))-(a.mid:ℝ)*b.mid) ((a.mid:ℝ)*b.mid-((a.mid*b.mid/shotScale:ℤ):ℝ)*P)).trans (add_le_add error hround)
  rw [sub_add_sub_cancel,show P*(P*(x*y))-((a.mid*b.mid/shotScale:ℤ):ℝ)*P =
      P*(P*(x*y)-((a.mid*b.mid/shotScale:ℤ):ℝ)) by ring,abs_mul,abs_of_pos Pp] at H
  change |P*(x*y)-((a.mid*b.mid/shotScale:ℤ):ℝ)|≤((q/shotScale+2:ℤ):ℝ)
  push_cast
  apply (mul_le_mul_iff_right₀ Pp).mp
  change (q:ℝ)≤((q/shotScale:ℤ):ℝ)*P+P at D
  nlinarith only [H,D]

end ShotIntBall
end KS.Stability