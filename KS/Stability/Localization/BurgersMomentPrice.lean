import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
namespace KS.Stability
/-- Uniform local control of all three Burgers observables by fourth
error. The parameter is chosen before the sequence index. -/
theorem local_burgers_moment_price (x y δ : ℝ) (hd : 0<δ) (hs : δ≤1) :
    |x-y|+|x^2-y^2|+|x^3-y^3|≤12*δ*(1+y^4+((x-y)/δ)^4) := by
  let a := (x-y)/δ
  have eqn : x=y+δ*a := by dsimp [a]; field_simp [hd.ne']; ring
  let z := max 1 (max |a| |y|)
  have z1 : 1≤z := le_max_left .. 
  have az : |a|≤z := (le_max_left ..).trans (le_max_right ..)
  have yz : |y|≤z := (le_max_right ..).trans (le_max_right ..)
  have zp := zero_le_one.trans z1
  have G : z^4≤1+y^4+a^4 := by
    dsimp [z]
    rcases le_total (max |a| |y|) 1 with h|h
    · rw [max_eq_left h]; nlinarith only [sq_nonneg (y^2),sq_nonneg (a^2)]
    · rw [max_eq_right h]
      rcases le_total |a| |y| with hh|hh
      · rw [max_eq_right hh,←abs_pow,abs_of_nonneg (by positivity)]; nlinarith only [sq_nonneg (a^2)]
      · rw [max_eq_left hh,←abs_pow,abs_of_nonneg (by positivity)]; nlinarith only [sq_nonneg (y^2)]
  have da : |x-y|≤δ*z := by rw [eqn,add_sub_cancel_left,abs_mul,abs_of_pos hd]; gcongr
  have X : |x|≤2*z := by
    calc |x|=|y+δ*a| := congrArg abs eqn
         _≤|y|+|δ*a| := abs_add_le .. 
         _≤2*z := by rw [abs_mul,abs_of_pos hd]; nlinarith only [yz,az,mul_le_mul_of_nonneg_right hs (abs_nonneg a)]
  have Y : |x+y|≤3*z := (abs_add_le ..).trans (by linarith)
  have sq : |x^2-y^2|≤(δ*z)*(3*z) := by
    rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul]; exact mul_le_mul da Y (abs_nonneg _) (by positivity)
  have xy : |x*y|≤2*z*z := by rw [abs_mul]; exact mul_le_mul X yz (abs_nonneg _) (by positivity)
  have sum : |x^2+x*y+y^2|≤7*z^2 := by
    calc _≤|x^2+x*y|+|y^2| := abs_add_le ..
         _≤|x^2|+|x*y|+|y^2| := by linarith only [abs_add_le (x^2) (x*y)]
         _≤_ := by
           rw [abs_of_nonneg (sq_nonneg x),abs_of_nonneg (sq_nonneg y),←sq_abs x,←sq_abs y]
           nlinarith only [xy,pow_le_pow_left₀ (abs_nonneg x) X 2,pow_le_pow_left₀ (abs_nonneg y) yz 2]
  have cube : |x^3-y^3|≤(δ*z)*(7*z^2) := by
    rw [show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring,abs_mul]; exact mul_le_mul da sum (abs_nonneg _) (by positivity)
  have cost : z+3*z^2+7*z^3≤12*(1+y^4+a^4) := by
    nlinarith only [G,pow_le_pow_right₀ z1 (show 1≤4 by decide),
      pow_le_pow_right₀ z1 (show 2≤4 by decide),pow_le_pow_right₀ z1 (show 3≤4 by decide),sq_nonneg (z^2)]
  nlinarith only [da,sq,cube,mul_le_mul_of_nonneg_left cost hd.le]
end KS.Stability

