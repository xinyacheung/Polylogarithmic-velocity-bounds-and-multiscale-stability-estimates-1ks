import KS.Stability.Localization.HyperbolicActualField
import KS.Stability.FiniteIntervals.HLBoxScale
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Exact hyperbolic change of variables for the quartic translation,
including the natural increment divisor that cancels the scale. -/
theorem local_hyperbolic_quartic (u w : ℝ→ℝ→ℝ) {B a b l h ξ M : ℝ} (bp : 0<B) (xp : 0<ξ) :
    let m := B^(1/2:ℝ)
    let T := B^(3/2:ℝ)
    (∀ t y,w t y=m*u (T*t) (B*y)) →
    (∫ t in T*a..T*b,∫ z in B*l..B*h,(u t (z+B*ξ)-u t z)^4)/Real.sqrt (B*ξ)≤M →
    (∫ t in a..b,∫ y in l..h,(w t (y+ξ)-w t y)^4)≤M*Real.sqrt ξ := by
  intro m T field paid
  have mp : 0<m := Real.rpow_pos_of_pos bp _
  have tp : 0<T := Real.rpow_pos_of_pos bp _
  have sq : m^2=B := by dsimp [m]; rw [←Real.rpow_natCast (B^(1/2:ℝ)) 2,←Real.rpow_mul bp.le]; norm_num
  have cube : m^3=T := by dsimp [m,T]; rw [←Real.rpow_natCast (B^(1/2:ℝ)) 3,←Real.rpow_mul bp.le]; norm_num
  have expr (t y : ℝ) : (w t (y+ξ)-w t y)^4=m^4*(u (T*t) (B*y+B*ξ)-u (T*t) (B*y))^4 := by
    rw [field,field,mul_add,←mul_sub,mul_pow]
  let f := fun t x => (u t (x+B*ξ)-u t x)^4
  have scale := finite_HL_box_scale f 0 0 T B a b l h (m^4) tp.ne' bp.ne'
  simp only [zero_add] at scale
  have factor : m^4*B⁻¹*T⁻¹=m⁻¹ := by rw [←cube,←sq]; field_simp [mp.ne']
  have root : Real.sqrt (B*ξ)=m*Real.sqrt ξ := by rw [Real.sqrt_mul bp.le,Real.sqrt_eq_rpow B]
  have H := (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos bp xp))).mp paid
  rw [root] at H
  simp only [expr]
  change (∫ t in a..b,∫ y in l..h,m^4*f (T*t) (B*y))≤_
  rw [scale,factor]
  apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr mp.le)).trans_eq
  field_simp [mp.ne']
end KS.Stability
