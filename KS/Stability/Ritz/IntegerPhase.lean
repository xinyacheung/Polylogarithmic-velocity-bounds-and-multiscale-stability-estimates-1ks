import KS.Stability.Ritz.Oscillator
import KS.Stability.ShockProfiles.ShootingIntegerBox
open Complex
namespace KS.Stability
structure RitzPhase where
  x : ℤ
  y : ℤ
  deriving DecidableEq, Repr, Inhabited
namespace RitzPhase
noncomputable def val (a : RitzPhase) : ℂ := ⟨(a.x:ℝ)/shotScale,(a.y:ℝ)/shotScale⟩
def step (a : RitzPhase) (r : ShotIntBox) : RitzPhase :=
  ⟨(r.re.mid*a.x-r.im.mid*a.y)/shotScale,(r.re.mid*a.y+r.im.mid*a.x)/shotScale⟩
theorem floor_defect (x : ℤ) :
    |((x/shotScale:ℤ):ℝ)*shotScale-x|≤(shotScale:ℝ) := by
  have E:=Int.emod_add_mul_ediv x shotScale
  have L:=Int.emod_nonneg x shot_scale_pos.ne'
  have U:=Int.emod_lt_of_pos x shot_scale_pos
  rw [abs_le]
  constructor <;> exact_mod_cast (by first
    | exact (show -shotScale≤x/shotScale*shotScale-x by nlinarith only [E,U])
    | exact (show x/shotScale*shotScale-x≤shotScale by nlinarith only [E,L,shot_scale_pos]))
theorem component_error (x : ℤ) :
    |((x/shotScale:ℤ):ℝ)/shotScale-(x:ℝ)/(shotScale:ℝ)^2|≤1/(shotScale:ℝ) := by
  have P : (0:ℝ)<shotScale := by exact_mod_cast shot_scale_pos
  rw [show ((x/shotScale:ℤ):ℝ)/shotScale-(x:ℝ)/(shotScale:ℝ)^2=
    (((x/shotScale:ℤ):ℝ)*shotScale-x)/(shotScale:ℝ)^2 by field_simp,abs_div,abs_of_pos (sq_pos_of_pos P)]
  apply (div_le_div_iff₀ (sq_pos_of_pos P) P).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (floor_defect x) P.le]
theorem step_error (a : RitzPhase) (r : ShotIntBox) :
    ‖(a.step r).val-a.val*r.center‖≤2/(shotScale:ℝ) := by
  apply (norm_le_abs_re_add_abs_im _).trans
  have R:=component_error (r.re.mid*a.x-r.im.mid*a.y)
  have I:=component_error (r.re.mid*a.y+r.im.mid*a.x)
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul] at R I
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,val,step,ShotIntBox.center]
  convert add_le_add R I using 1 <;> congr 2 <;> ring

end RitzPhase
end KS.Stability
