import KS.Stability.Localization.ContactOnPhysicalMeasure
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Duality price for the exact quadratic and cubic currents. Time-jet
error is paid in L² and space-jet error in L⁴. -/
theorem local_contact_jet_error_price (w t x δ : ℝ) (dp : 0<δ) :
    (1+w^2)*|t|+(1+|w|^3)*|x|≤4*δ*(1+w^4+(t/δ)^2+(x/δ)^4) := by
  let a := |w|
  let b := |t/δ|
  let c := |x/δ|
  have y (u v : ℝ) (hu : 0≤u) (hv : 0≤v) : 4*u^3*v≤3*u^4+v^4 := by
    nlinarith only [mul_nonneg (sq_nonneg (u-v)) (show 0≤3*u^2+2*u*v+v^2 by positivity)]
  have td : |t|=δ*b := by dsimp [b]; rw [abs_div,abs_of_pos dp]; field_simp
  have xd : |x|=δ*c := by dsimp [c]; rw [abs_div,abs_of_pos dp]; field_simp
  have a2 : a^2=w^2 := sq_abs _
  have a4 : a^4=w^4 := by dsimp [a]; rw [←abs_pow,abs_of_nonneg (by positivity)]
  have b2 : b^2=(t/δ)^2 := sq_abs _
  have c4 : c^4=(x/δ)^4 := by dsimp [c]; rw [←abs_pow,abs_of_nonneg (by positivity)]
  have B : (1+a^2)*b+(1+a^3)*c≤4*(1+a^4+b^2+c^4) := by
    nlinarith only [sq_nonneg (1-b),sq_nonneg (a^2-b),y a c (abs_nonneg _) (abs_nonneg _),y 1 c zero_le_one (abs_nonneg _),sq_nonneg b, pow_nonneg (abs_nonneg w) 4,pow_nonneg (abs_nonneg (x/δ)) 4]
  rw [td,xd,←a2,←a4,←b2,←c4]
  change (1+a^2)*(δ*b)+(1+a^3)*(δ*c)≤4*δ*(1+a^4+b^2+c^4)
  nlinarith only [mul_le_mul_of_nonneg_left B dp.le]
end KS.Stability