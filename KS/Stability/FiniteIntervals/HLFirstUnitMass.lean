import KS.Stability.FiniteIntervals.HLParentFirstSlice
open Set MeasureTheory
namespace KS.Stability
/-- Translate and renormalize an actual physical terminal slice. With the
old radius r and k chosen from its mass, every radius k L / 2 ball of the
unchanged child-frame solution has unit energy in the new units. -/
theorem finite_HL_first_unit_mass (v : ℝ → ℝ) (r k L c X A : ℝ)
    (hr : 0<r) (hk : 0<k)
    (mass : r^5*(∫ x in c-r*L/2..c+r*L/2,(v x)^2)≤A)
    (price : A≤k^5) :
    let rs := r/k
    let B := k*L/2
    let z := (c-X)/rs
    (∫ y in z-B..z+B,(rs^3*v (X+rs*y))^2)≤1 := by
  intro rs B z
  have sp : 0<rs := div_pos hr hk
  have x1 : X+rs*(z-B)=c-r*L/2 := by dsimp [z,rs,B]; field_simp [hr.ne',hk.ne']; ring
  have x2 : X+rs*(z+B)=c+r*L/2 := by dsimp [z,rs,B]; field_simp [hr.ne',hk.ne']; ring
  have square (y : ℝ) : (rs^3*v (X+rs*y))^2=rs^6*(v (X+rs*y))^2 := by ring
  simp only [square,intervalIntegral.integral_const_mul]
  have changeVar := intervalIntegral.integral_comp_add_mul (fun x => (v x)^2) (a:=z-B) (b:=z+B) sp.ne' X
  rw [changeVar,smul_eq_mul,x1,x2]
  let I := ∫ x in c-r*L/2..c+r*L/2,(v x)^2
  have scale : rs^6*rs⁻¹=(k^5)⁻¹*r^5 := by dsimp [rs]; field_simp [hr.ne',hk.ne']
  change rs^6*(rs⁻¹*I)≤1
  rw [←mul_assoc,scale,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mass.trans price) (inv_nonneg.mpr (pow_nonneg hk.le 5))).trans_eq (inv_mul_cancel₀ (pow_ne_zero _ hk.ne'))
end KS.Stability
