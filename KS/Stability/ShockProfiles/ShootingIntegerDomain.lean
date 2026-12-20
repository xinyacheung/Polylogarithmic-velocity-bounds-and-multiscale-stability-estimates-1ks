import KS.Stability.ShockProfiles.ShootingIntegerData
import KS.Stability.ShockProfiles.ShootingPhysicalRoot
open Complex Metric Set
namespace KS.Stability.ShotIntegerCertificate
def arg (rad : ℤ) : ShotIntBox :=
  ⟨⟨453521245954688900000000,rad⟩,⟨-185365956211130250000000,rad⟩⟩
def centerP : ℝ×ℝ := ((shotA:ℝ),(shotB:ℝ))
def dir (axis : Bool) : ShotIntBox :=
  if axis then .whole 1 else ⟨⟨0,0⟩,⟨-1000000000000000000000000,0⟩⟩
theorem convert_ball {b : ShockBall} {i : ShotIntBall} {x : ℝ} (hb : b.Holds x)
    (mid : (i.mid:ℚ)=(shotScale:ℚ)*b.mid) (rad : (i.rad:ℚ)=(shotScale:ℚ)*b.rad) :
    i.Holds x := by
  have P : (0:ℝ)≤shotScale := by norm_num [shotScale]
  have M : (i.mid:ℝ)=(shotScale:ℝ)*b.mid := by exact_mod_cast mid
  have R : (i.rad:ℝ)=(shotScale:ℝ)*b.rad := by exact_mod_cast rad
  change |(shotScale:ℝ)*x-i.mid|≤(i.rad:ℝ)
  rw [M,R,←mul_sub,abs_mul,abs_of_nonneg P]
  exact mul_le_mul_of_nonneg_left hb P
theorem parameters {ε r : ℝ} (ep : 0≤ε) (eu : ε≤1/10^19)
    (rl : 99/100≤r) (ru : r≤1) (root : r^3+ε*r=1) :
    e.Holds (ε:ℂ) ∧ z.Holds ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩ := by
  obtain ⟨h,k⟩:=shot_parameters_enclosed ep eu rl ru root
  exact ⟨⟨convert_ball h.1 (by norm_num [e,shotE,shotScale]) (by norm_num [e,shotE,shotScale]),
    convert_ball h.2 (by norm_num [e,shotE,shotScale,ShockBall.exactQ]) (by norm_num [e,shotE,shotScale,ShockBall.exactQ])⟩,
    ⟨convert_ball k.1 (by norm_num [z,shotZ,shotScale]) (by norm_num [z,shotZ,shotScale]),
    convert_ball k.2 (by norm_num [z,shotZ,shotScale]) (by norm_num [z,shotZ,shotScale])⟩⟩
theorem center_arg : (arg 0).Holds (shotArg centerP) := by
  norm_num [arg,shotArg,centerP,shotA,shotB,ShotIntBox.Holds,ShotIntBall.Holds,shotScale]
theorem whole_arg {p : ℝ×ℝ} (hp : p∈closedBall centerP (shotR:ℝ)) :
    (arg (10^18)).Holds (shotArg p) ∧ ‖shotArg p‖<1/2 := by
  change max |p.1-(shotA:ℝ)| |p.2-(shotB:ℝ)|≤(shotR:ℝ) at hp
  have H:=shot_parameter_disk (max_le_iff.mp hp).1 (max_le_iff.mp hp).2
  refine ⟨⟨?_,?_⟩,H.2.trans (by norm_num)⟩
  · exact convert_ball H.1.1 (by norm_num [arg,shotScale,shotParam,shotA]) (by norm_num [arg,shotScale,shotParam,shotR])
  · exact convert_ball H.1.2 (by norm_num [arg,shotScale,shotParam,shotB]) (by norm_num [arg,shotScale,shotParam,shotR])
theorem holds_dir (axis : Bool) : (dir axis).Holds (shotDir axis) := by
  cases axis <;> norm_num [dir,shotDir,ShotIntBox.Holds,ShotIntBall.Holds,ShotIntBox.whole,ShotIntBall.whole,shotScale]
end KS.Stability.ShotIntegerCertificate