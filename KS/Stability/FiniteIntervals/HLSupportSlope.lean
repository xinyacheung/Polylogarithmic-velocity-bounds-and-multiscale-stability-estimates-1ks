import KS.Stability.FiniteIntervals.HLAdjacentDoubling
open Set
namespace KS.Stability
/-- Two outer evaluations of a quadratic lower support control the original
interval slope once the adjacent jumps have been summed. -/
theorem finite_HL_support_slope (F : ℝ → ℝ) (x r R h p D e : ℝ)
    (hr : 0<r) (hR : 2*r≤R) (hh : 0<h) (hD : 0≤D) (he : 0≤e)
    (suppR : p*R-D-R^2/(2*h)≤F (x+R)-F x)
    (suppL : p*(r-R)-D-(r-R)^2/(2*h)≤F (x+r-R)-F x)
    (sl : (F (x+R)-F x)/R-e≤(F (x+r)-F x)/r)
    (sr : (F (x+r)-F x)/r≤(F (x+r)-F (x+r-R))/R+e) :
    |(F (x+r)-F x)/r-p|≤2*(D/R+R/(2*h)+e) := by
  let S := (F (x+r)-F x)/r
  have Rp : 0<R := by linarith only [hr,hR]
  have Si : S*r=F (x+r)-F x := div_mul_cancel₀ _ hr.ne'
  have l := (div_le_iff₀ Rp).mp (show (F (x+R)-F x)/R≤S+e by linarith only [sl])
  have u := (le_div_iff₀ Rp).mp (show S-e≤(F (x+r)-F (x+r-R))/R by linarith only [sr])
  let B := D/R+R/(2*h)+e
  have Bpos : 0≤B := by dsimp [B]; positivity
  have Bi : B*R=D+R^2/(2*h)+e*R := by dsimp [B]; field_simp
  have sq : (r-R)^2/(2*h)≤R^2/(2*h) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg hr.le (show 0≤2*R-r by linarith only [hR,hr])]
  change |S-p|≤2*B
  apply abs_le.mpr
  constructor
  · have z : (p-S)*R≤B*R := by linarith only [l,suppR,Bi]
    have := (mul_le_mul_iff_left₀ Rp).mp z
    linarith
  · by_contra! fail
    have big := mul_pos (sub_pos.mpr fail) (show 0<R-r by linarith only [hR,hr])
    have rest := mul_nonneg Bpos (show 0≤R-2*r by linarith only [hR])
    nlinarith only [big,rest,Bi,u,Si,suppL,sq]
end KS.Stability
