import KS.Stability.FiniteIntervals.HLCommonBirthComparison
open Set
namespace KS.Stability
/-- The receiving test has radius four, the normalized frame speed is at
most one, and the complete finite minimizer region lies in [-10,10].
All shifts retain exactly the same finite birth interval. -/
theorem finite_HL_moving_birth_floor {F : ℝ → ℝ} {l h v D y : ℝ}
    (hl : l≤ -10) (hh : 10≤h) (hv : |v|≤1) (hy : |y|≤4)
    (lip : ∀ z∈Icc l h,∀ w∈Icc l h,|F z-F w|≤|z-w|)
    (osc : ∀ z∈Icc (-10:ℝ) 10,∀ w∈Icc (-10:ℝ) 10, |F z-F w-v*(z-w)|≤D) :
    F y+v^2-D≤finiteProtectedHLValue F l h 2 (y+2*v) := by
  obtain ⟨yl,yr⟩ := abs_le.mp hy
  obtain ⟨vl,vr⟩ := abs_le.mp hv
  have within : y+2*v∈Icc l h := ⟨by linarith,by linarith⟩
  have lip1 (z : ℝ) (hz : z∈Icc l h) (w : ℝ) (hw : w∈Icc l h) : |F z-F w|≤1*|z-w| :=
    by simpa only [one_mul] using lip z hz w hw
  obtain ⟨w,hw,hm,Q,all⟩ := finiteProtectedHLValue_attained (by norm_num : (0:ℝ)<2)
    (by norm_num : (0:ℝ)≤1) within lip1
  have test := hm (y+2*v) within
  simp only [shallowForesightAction,sub_self,zero_pow (by decide : 2≠0),zero_div,add_zero] at test
  have near := (abs_le.mp (all w hw test))
  have zone : w∈Icc (-10:ℝ) 10 := ⟨by linarith only [near.1,yl,vl],by linarith only [near.2,yr,vr]⟩
  have H := (abs_le.mp (osc w zone y ⟨by linarith,by linarith⟩)).1
  rw [Q]
  unfold shallowForesightAction
  nlinarith only [H,sq_nonneg (w-y)]
end KS.Stability
