import KS.Stability.FiniteIntervals.HLBoxScale
open Set MeasureTheory
namespace KS.Stability
/-- Exact square-slice, cubic spacetime, and dissipative spacetime Jacobians
for the same receiving hyperbolic velocity. No global integral enters. -/
theorem local_hyperbolic_jacobians (u w : ℝ→ℝ→ℝ) {B a b l h : ℝ} (bp : 0<B) :
    let m := B^(1/2:ℝ)
    let T := B^(3/2:ℝ)
    let ν := B^(-(5/2:ℝ))
    (∀ t y,w t y=m*u (T*t) (B*y)) →
    (∀ t∈Icc a b,∀ y,iteratedDeriv 2 (w t) y=m*B^2*iteratedDeriv 2 (u (T*t)) (B*y)) →
    (∀ t,(∫ y in l..h,(w t y)^2)=∫ z in B*l..B*h,(u (T*t) z)^2) ∧
    (∫ t in a..b,∫ y in l..h,|w t y|^3)=B⁻¹*(∫ s in T*a..T*b,∫ z in B*l..B*h,|u s z|^3) ∧
    (a≤b → ν*(∫ t in a..b,∫ y in l..h,(iteratedDeriv 2 (w t) y)^2)=
      ∫ s in T*a..T*b,∫ z in B*l..B*h,(iteratedDeriv 2 (u s) z)^2) := by
  intro m T ν field jet
  have mp : 0<m := Real.rpow_pos_of_pos bp _
  have tp : 0<T := Real.rpow_pos_of_pos bp _
  have pow (n : ℕ) : m^n=B^((1/2:ℝ)*n) := by
    dsimp [m]; rw [←Real.rpow_natCast (B^(1/2:ℝ)) n,←Real.rpow_mul bp.le]
  have sq : m^2=B := by rw [pow]; norm_num
  have cube : m^3=T := by dsimp [T]; rw [pow]; norm_num
  have nu : ν=(m^5)⁻¹ := by dsimp [ν]; rw [pow,←Real.rpow_neg bp.le]; norm_num
  constructor
  · intro t
    have expr (y : ℝ) : (w t y)^2=B*(u (T*t) (B*y))^2 := by rw [field,mul_pow,sq]
    simp only [expr,intervalIntegral.integral_const_mul]
    have ch := intervalIntegral.integral_comp_add_mul (fun z => (u (T*t) z)^2) (a:=l) (b:=h) bp.ne' 0
    simp only [zero_add,smul_eq_mul] at ch
    rw [ch,←mul_assoc,mul_inv_cancel₀ bp.ne',one_mul]
  constructor
  · have expr (t y : ℝ) : |w t y|^3=T*|u (T*t) (B*y)|^3 := by rw [field,abs_mul,abs_of_pos mp,mul_pow,cube]
    simp only [expr]
    have ch := finite_HL_box_scale (fun s z => |u s z|^3) 0 0 T B a b l h T tp.ne' bp.ne'
    simp only [zero_add] at ch
    rwa [show T*B⁻¹*T⁻¹=B⁻¹ by field_simp [tp.ne']] at ch
  · intro ab
    let j := fun s z => (iteratedDeriv 2 (u s) z)^2
    have move := intervalIntegral.integral_congr (μ:=volume) (a:=a) (b:=b) (f:=fun t => ∫ y in l..h,(iteratedDeriv 2 (w t) y)^2)
      (g:=fun t => ∫ y in l..h,(m*B^2)^2*j (T*t) (B*y)) (fun t ht => by
        apply intervalIntegral.integral_congr; intro y _
        change (iteratedDeriv 2 (w t) y)^2=(m*B^2)^2*(iteratedDeriv 2 (u (T*t)) (B*y))^2
        rw [jet t (by rwa [uIcc_of_le ab] at ht),mul_pow])
    rw [move]
    have ch := finite_HL_box_scale j 0 0 T B a b l h ((m*B^2)^2) tp.ne' bp.ne'
    simp only [zero_add] at ch
    rw [ch,←mul_assoc,show ν*((m*B^2)^2*B⁻¹*T⁻¹)=1 by rw [nu,←cube,←sq]; field_simp [mp.ne'],one_mul]
end KS.Stability