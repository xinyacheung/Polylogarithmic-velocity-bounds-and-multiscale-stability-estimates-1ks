import KS.Stability.FiniteIntervals.ProtectedHLFourthPrimitives

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

theorem finiteProtectedHL_G_cost {v D B : ℝ} (hv : |v|≤2)
    (hD : 0≤D) (hDB : D≤B) :
    (v^3/3+D^2*v)^2≤8*(1+B^2)*(v^4+D^2) := by
  have hv₂ : v^2≤4 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    norm_num only [sq_abs] at h
    exact h
  have hD₂ : D^2≤B^2 := pow_le_pow_left₀ hD hDB 2
  have hD₄ : D^4≤B^2*D^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hD₂ (sq_nonneg D)]
  have hD₄v₂ := mul_le_mul hD₄ hv₂ (sq_nonneg v)
    (show 0≤B^2*D^2 by positivity)
  have hv₆ := mul_le_mul_of_nonneg_right hv₂ (sq_nonneg (v^2))
  nlinarith only [sq_nonneg (v^3/3-D^2*v),hD₄v₂,hv₆,
    mul_nonneg (sq_nonneg B) (sq_nonneg (v^2)),sq_nonneg D,sq_nonneg (v^2)]

theorem finiteProtectedHL_H_cost {phi v D B : ℝ} (hv : |v|≤2)
    (hphi : |phi|≤D) (hDB : D≤B) (hB : 1≤B) :
    |(phi-v)*(phi*(v^4/12+D^2*v^2/2)-v^5/15-D^2*v^3/3)|≤
      15*B^2*(v^4+D^2) := by
  let K := v^4/12+D^2*v^2/2
  let H := phi*K-v^5/15-D^2*v^3/3
  have hD : 0≤D := (abs_nonneg phi).trans hphi
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hK : 0≤K := by dsimp [K]; positivity
  have hv₂ : v^2≤4 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    norm_num only [sq_abs] at h
    exact h
  have hav₃ : |v|^3≤8 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 3
    norm_num at h
    exact h
  have hav₄ : |v|^4=v^4 := by rw [←abs_pow,abs_of_nonneg (by positivity : 0≤v^4)]
  have hav₅ : |v|^5≤2*v^4 := by
    have h := mul_le_mul_of_nonneg_right hv (pow_nonneg (abs_nonneg v) 4)
    rw [hav₄] at h
    calc
      |v|^5=|v| *v^4 := by rw [←hav₄]; ring
      _ ≤ 2*v^4 := h
  have hKbound : K≤v^4/12+2*D^2 := by
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_left hv₂ (sq_nonneg D)]
  have hphiK : |phi| *K≤B*(v^4/12+2*D^2) :=
    (mul_le_mul_of_nonneg_right (hphi.trans hDB) hK).trans
      (mul_le_mul_of_nonneg_left hKbound hB₀)
  have hHabs : |H|≤|phi| *K+|v|^5/15+D^2*|v|^3/3 := by
    calc
      |H|≤|phi*K-v^5/15|+|D^2*v^3/3| := abs_sub _ _
      _ ≤ |phi*K|+|v^5/15|+|D^2*v^3/3| := by linarith only [abs_sub (phi*K) (v^5/15)]
      _ = _ := by
        rw [abs_mul,abs_of_nonneg hK,abs_div,abs_pow,abs_div,abs_mul,
          abs_of_nonneg (sq_nonneg D),abs_pow]
        norm_num
  have hHbound : |H|≤(B/12+2/15)*v^4+(2*B+8/3)*D^2 := by
    have h₃ := mul_le_mul_of_nonneg_left hav₃ (sq_nonneg D)
    nlinarith only [hHabs,hphiK,hav₅,h₃]
  have hcoef₁ : B/12+2/15≤5*B := by linarith only [hB]
  have hcoef₂ : 2*B+8/3≤5*B := by linarith only [hB]
  have hHcoarse : |H|≤5*B*(v^4+D^2) := by
    nlinarith only [hHbound,mul_le_mul_of_nonneg_right hcoef₁ (by positivity : 0≤v^4),
      mul_le_mul_of_nonneg_right hcoef₂ (sq_nonneg D)]
  have hsub : |phi-v|≤3*B :=
    (abs_sub phi v).trans (by linarith only [hphi,hDB,hv,hB])
  have hprod := mul_le_mul hsub hHcoarse (abs_nonneg H) (show 0≤3*B by positivity)
  change |(phi-v)*H|≤_
  rw [abs_mul]
  nlinarith only [hprod]


end KS.Stability
