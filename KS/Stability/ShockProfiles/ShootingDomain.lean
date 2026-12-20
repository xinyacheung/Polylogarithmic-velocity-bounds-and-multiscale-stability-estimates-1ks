import KS.Stability.ShockProfiles.ShootingComplexBox
open Complex
namespace KS.Stability
def shotE : ShockBox := ⟨⟨0,10^(-19:ℤ)⟩,.exactQ 0⟩
def shotZ : ShockBox := ⟨⟨1/2,10^(-19:ℤ)⟩,⟨0.866025403784438647,10^(-18:ℤ)⟩⟩
def shotA : ℚ := 0.4535212459546889
def shotB : ℚ := 0.18536595621113025
def shotR : ℚ := 1/1000000
def shotParam (s : ℚ) : ShockBox := ⟨⟨shotA,s⟩,⟨-shotB,s⟩⟩
theorem shot_parameters_enclosed {ε r : ℝ} (ep : 0≤ε) (eu : ε≤1/10^19)
    (rl : 99/100≤r) (ru : r≤1) (root : r^3+ε*r=1) :
    shotE.Holds (ε:ℂ) ∧ shotZ.Holds ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩ := by
  have r0 : 0≤r := by linarith
  have r3 : r^3≤r := by nlinarith only [mul_nonneg (sub_nonneg.mpr ru) (mul_nonneg r0 (show 0≤1+r by linarith))]
  have rmin : 1-1/10^19≤r := by nlinarith only [root,r3,mul_le_mul_of_nonneg_left ru ep,eu]
  have sq := Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity)
  have nonneg := Real.sqrt_nonneg (3*r^2+4*ε)
  have r2u := pow_le_pow_left₀ r0 ru 2
  have r2l := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/10^19) rmin 2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · norm_num [shotE,ShockBall.Holds,abs_of_nonneg ep]; norm_num at eu; exact eu
  · simp [shotE,ShockBall.Holds,ShockBall.exactQ]
  · norm_num [shotZ,ShockBall.Holds,abs_le];constructor <;> linarith
  · norm_num [shotZ,ShockBall.Holds,abs_le]
    constructor
    · nlinarith only [sq,r2l,ep,nonneg,sq_nonneg (Real.sqrt (3*r^2+4*ε) - 2*0.866025403784438646)]
    · by_contra! h
      nlinarith only [sq,r2u,eu,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤2*0.866025403784438648)
        (show 2*0.866025403784438648<Real.sqrt (3*r^2+4*ε) by linarith)]
theorem shot_parameter_disk {a b : ℝ} (ha : |a-(shotA:ℝ)|≤(shotR:ℝ))
    (hb : |b-(shotB:ℝ)|≤(shotR:ℝ)) :
    (shotParam shotR).Holds ⟨a,-b⟩ ∧ ‖(⟨a,-b⟩:ℂ)‖<0.499 := by
  constructor
  · exact ⟨ha,by change |-b-((-shotB:ℚ):ℝ)|≤_; rw [Rat.cast_neg,neg_sub_neg,abs_sub_comm];exact hb⟩
  · rw [Complex.norm_def,Real.sqrt_lt' (by norm_num : (0:ℝ)<0.499)]
    norm_num [ShockBall.Holds,shotA,shotB,shotR,abs_le] at ha hb
    have ax : a^2≤(0.454:ℝ)^2 := by apply pow_le_pow_left₀ <;> linarith
    have bx : b^2≤(0.186:ℝ)^2 := by apply pow_le_pow_left₀ <;> linarith
    simp only [Complex.normSq_apply];nlinarith


end KS.Stability