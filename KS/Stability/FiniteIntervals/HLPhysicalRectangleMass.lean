import KS.Stability.FiniteIntervals.HLTrueRectangleMassRate
import KS.Stability.FiniteIntervals.HLTrueRescale
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- The receiving square mass is exactly that of the true physical velocity
in the fixed frame p+q, on an ordinary finite rectangle in space and time. -/
theorem finite_HL_physical_rectangle_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L l h q A : ℝ) (hs : 0<s) (hr : 0<r) (hL : 1≤L)
    (hl : l≤ -10) (hh : 10≤h) (hq : |q|≤(r^3)⁻¹) (hA : 0≤A)
    (hr₁ : r^2≤1) (anti : (r^2)^2≤L^(-(6/25:ℝ))) :
    let T := r^4*L
    let W := r*L
    let X := fun y => x₀+r*(L*y)
    let H := physicalKSGalileanHeight φ hφ p s
    (∀ t∈Icc s (s+2*T),∀ x∈Icc (X l) (X h),|physicalKSGalileanVelocity φ hφ p s t x|≤(r^3)⁻¹) →
    (∀ z∈Icc (X (-10)) (X 10),∀ w∈Icc (X (-10)) (X 10),
      r^2*|H s z-H s w-q*(z-w)|≤A*L^(19/25:ℝ)) →
    (∀ z∈Icc (X (-6)) (X 6),r^2*(finiteProtectedHLValue (H s) (X l) (X h) (2*T) z-H (s+2*T) z)
      ≤A*(Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L)) →
    (∫ t in s..s+2*T,∫ x in x₀-W..x₀+W,(physicalKSGalileanVelocity φ hφ (p+q) s t x)^2)≤
      (L^2/r)*(16*(6*A+2*(rayKernelCost 3+rayKernelCost 1))*L^(-(6/25:ℝ))) := by
  intro T W X H cap osc low
  have lp := zero_lt_one.trans_le hL
  have wp : 0<W := mul_pos hr lp
  have tp : 0<T := mul_pos (pow_pos hr _) lp
  let v := r^3*q
  have hv : |v|≤1 := by
    dsimp [v]; rw [abs_mul,abs_of_pos (pow_pos hr 3)]
    exact (mul_le_mul_of_nonneg_left hq (pow_nonneg hr.le 3)).trans (by rw [mul_inv_cancel₀ (pow_ne_zero _ hr.ne')])
  let a := -(s/(2*T))
  have an : a<0 := neg_neg_of_pos (div_pos hs (by positivity))
  have ap : 0<s+r^4*(L*a) := by
    have eq : s+r^4*(L*a)=s/2 := by dsimp [a,T]; field_simp [hr.ne',lp.ne']; ring
    rw [eq]; exact half_pos hs
  have mono : Monotone X := fun y z hy => by dsimp [X]; gcongr
  have mapped {a b z : ℝ} (hz : z∈Icc a b) : X z∈Icc (X a) (X b) := ⟨mono hz.1,mono hz.2⟩
  let S := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
  let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
  have c (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (z : ℝ) (hz : z∈Icc l h) : |U t z|≤1 := by
    have time : s+r^4*(L*t)∈Icc s (s+2*T) := by
      change _∈Icc s (s+2*(r^4*L))
      have low := mul_nonneg tp.le ht.1
      have up := mul_le_mul_of_nonneg_left ht.2 tp.le
      dsimp only [T] at low up
      constructor <;> nlinarith only [low,up]
    change |r^3*physicalKSGalileanVelocity φ hφ p s _ (X z)|≤1
    rw [abs_mul,abs_of_pos (pow_pos hr 3)]
    exact (mul_le_mul_of_nonneg_left (cap _ time _ (mapped hz)) (pow_nonneg hr.le _)).trans (by rw [mul_inv_cancel₀ (pow_ne_zero _ hr.ne')])
  have scale : (L^(19/25:ℝ))/L=L^(-(6/25:ℝ)) := by rw [←Real.rpow_sub_one lp.ne']; norm_num
  have d (z : ℝ) (hz : z∈Icc (-10:ℝ) 10) (w : ℝ) (hw : w∈Icc (-10:ℝ) 10) :
      |S 0 z-S 0 w-v*(z-w)|≤A*L^(-(6/25:ℝ)) := by
    have eq : S 0 z-S 0 w-v*(z-w)=(r^2/L)*(H s (X z)-H s (X w)-q*(X z-X w)) := by
      simp only [S,finiteProtectedHLSlowHeight,mul_zero,add_zero,H,X,v]
      field_simp [lp.ne']; ring
    rw [eq,abs_mul,abs_of_pos (div_pos (sq_pos_of_pos hr) lp)]
    have B := div_le_div_of_nonneg_right (osc _ (mapped hz) _ (mapped hw)) lp.le
    rw [mul_div_assoc A _ _,scale] at B
    convert B using 1; ring
  have hc : Continuous (H s) := continuous_iff_continuousAt.mpr (fun z =>
    (hasDerivAt_physicalKSGalileanHeight_space φ hφ p s s z hs).continuousAt)
  have e (z : ℝ) (hz : z∈Icc (-6:ℝ) 6) : finiteProtectedHLValue (S 0) l h 2 z-S 2 z≤
      A*(Real.sqrt (2*L*Real.log (2+2*L))/L+2*(r^2)^2) := by
    have Q := finite_HL_value_rescale (H s) hc x₀ r L 2 l h z hr lp (by norm_num) (by linarith)
    have time : r^4*(L*2)=2*T := by dsimp [T]; ring
    change finiteProtectedHLValue (fun z => (r^2/L)*H s (X z)) l h 2 z=(r^2/L)*_ at Q
    have birth : S 0=(fun z => (r^2/L)*H s (X z)) := by funext z; simp [S,finiteProtectedHLSlowHeight,H,X]
    rw [birth,Q]
    change (r^2/L)*finiteProtectedHLValue (H s) (X l) (X h) (r^4*(L*2)) (X z)-(r^2/L)*H (s+r^4*(L*2)) (X z)≤_
    rw [time,←mul_sub]
    have B := div_le_div_of_nonneg_right (low _ (mapped hz)) lp.le
    convert B using 1 <;> field_simp [lp.ne']
  have P := finite_HL_true_rectangle_mass_rate φ hφ p s x₀ r L a l h v A hL an ap hl hh hv hA hr₁ anti c d e
  let V := fun t x => (physicalKSGalileanVelocity φ hφ (p+q) s t x)^2
  have frame (t y : ℝ) : (U t (v*t+y)-v)^2=r^6*V (s+T*t) (x₀+W*y) := by
    dsimp [U,v,V,T,W,finiteProtectedHLSlowVelocity,physicalKSNormalizedVelocity,physicalKSGalileanVelocity]
    rw [show s+r^4*(L*t)=s+r^4*L*t by ring]
    rw [show x₀+r*(L*(r^3*q*t+y))+p*(s+r^4*L*t-s)=x₀+r*L*y+(p+q)*(s+r^4*L*t-s) by ring]
    ring
  let F := fun t : ℝ => ∫ x in x₀-W..x₀+W,V t x
  have changeSpace (t : ℝ) : (∫ y in (-1:ℝ)..1,(U t (v*t+y)-v)^2)= (r^6/W)*F (s+T*t) := by
    simp only [frame,intervalIntegral.integral_const_mul]
    have c := intervalIntegral.integral_comp_add_mul (V (s+T*t)) (a:=(-1:ℝ)) (b:=1) wp.ne' x₀

    simp only [mul_neg_one,mul_one,smul_eq_mul,←sub_eq_add_neg] at c
    rw [c]; dsimp [F]; ring
  change (∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(U t (v*t+y)-v)^2)≤_ at P
  simp only [changeSpace,intervalIntegral.integral_const_mul] at P
  have cT := intervalIntegral.integral_comp_add_mul F (a:=(0:ℝ)) (b:=2) tp.ne' s

  simp only [mul_zero,add_zero,smul_eq_mul] at cT
  rw [cT,mul_comm T 2] at P
  change (∫ t in s..s+2*T,F t)≤_
  have eq : L^2/r*(r^6/W*T⁻¹)=1 := by dsimp [W,T]; field_simp [hr.ne',lp.ne']
  have bound := mul_le_mul_of_nonneg_left P (show 0≤L^2/r by positivity)
  rwa [←mul_assoc,←mul_assoc,show L^2/r*(r^6/W)*T⁻¹=L^2/r*(r^6/W*T⁻¹) by ring,eq,one_mul] at bound
end KS.Stability
