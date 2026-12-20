import KS.Stability.FiniteIntervals.ProtectedHLFourthCosts

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

theorem finiteProtectedHL_P0_cost {phi v V D B : ℝ} (hv : |v|≤2)
    (hphi : |phi|≤D) (hDB : D≤B) :
    ((phi-v)*(phi*v-(v^2+V)/2))^2≤
      16*(B^2+4)*(D^2+v^4+V^2) := by
  have hD : 0≤D := (abs_nonneg phi).trans hphi
  have hv₂ : v^2≤4 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    norm_num only [sq_abs] at h
    exact h
  have hphi₂ : phi^2≤D^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg phi) hphi 2
    simpa only [sq_abs] using h
  have hD₂ : D^2≤B^2 := pow_le_pow_left₀ hD hDB 2
  have hphiV := mul_le_mul hphi₂ hv₂ (sq_nonneg v) (sq_nonneg D)
  have hP : (phi*v-(v^2+V)/2)^2≤8*D^2+v^4+V^2 := by
    nlinarith only [sq_nonneg (phi*v+(v^2+V)/2),sq_nonneg (v^2-V),hphiV]
  have hdiff : (phi-v)^2≤2*(B^2+4) := by
    nlinarith only [sq_nonneg (phi+v),hphi₂,hD₂,hv₂]
  have hprod := mul_le_mul hdiff hP (sq_nonneg (phi*v-(v^2+V)/2))
    (show 0≤2*(B^2+4) by positivity)
  have hrest := mul_nonneg (show 0≤B^2+4 by positivity)
    (show 0≤v^4+V^2 by positivity)
  nlinarith only [hprod,hrest]

theorem finiteProtectedHL_curvature_cost {temp psixx v D B C : ℝ}
    (hv : |v|≤2) (hD : 0≤D) (hDB : D≤B)
    (hcurv : |temp*psixx|≤C*D^2) :
    temp^2*psixx^2*v^2≤4*C^2*B^2*D^2 := by
  have hv₂ : v^2≤4 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    norm_num only [sq_abs] at h
    exact h
  have hc := pow_le_pow_left₀ (abs_nonneg (temp*psixx)) hcurv 2
  rw [sq_abs] at hc
  have hD₂ : D^2≤B^2 := pow_le_pow_left₀ hD hDB 2
  have hD₄ := mul_le_mul_of_nonneg_right hD₂ (sq_nonneg D)
  have hC := mul_le_mul_of_nonneg_left hD₄ (sq_nonneg C)
  have hcV := mul_le_mul hc hv₂ (sq_nonneg v) (sq_nonneg (C*D^2))
  nlinarith only [hC,hcV]


end KS.Stability
