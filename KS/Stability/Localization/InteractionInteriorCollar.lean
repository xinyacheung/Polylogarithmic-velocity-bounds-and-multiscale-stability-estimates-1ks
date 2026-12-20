import KS.Stability.Localization.InteractionNaturalPrices
namespace KS.Stability
/-- The complete logarithmic margin still fits around every center of
any fixed rescaled compact, once the true parent scale grows. -/
theorem local_interaction_interior_collar {A B C R c x : ℝ} (a1 : 1≤A) (b1 : 1≤B) (c1 : 1≤C)
    (wide : Real.exp R≤B) (center : |c|≤R*B)
    (near : |x-c|≤C*B*(1+Real.log (2+A+B))) :
    |x|≤2*C*B*(1+Real.log (2+A+B)) := by
  let L := Real.log (2+A+B)
  have bp := zero_lt_one.trans_le b1
  have lg : 0≤L := Real.log_nonneg (by linarith only [a1,b1])
  have Rle : R≤L := by
    have H := Real.log_le_log (Real.exp_pos R) (wide.trans (by linarith only [a1] : B≤2+A+B))
    rwa [Real.log_exp] at H
  have room : R*B≤C*B*(1+L) := by
    nlinarith only [mul_le_mul_of_nonneg_right Rle bp.le,mul_le_mul_of_nonneg_right c1 (mul_nonneg bp.le lg),
      mul_le_mul_of_nonneg_right c1 bp.le,bp]
  have add := abs_add_le (x-c) c
  rw [sub_add_cancel] at add
  change _≤2*C*B*(1+L)
  change |x-c|≤C*B*(1+L) at near
  nlinarith only [add,near,center,room]
end KS.Stability