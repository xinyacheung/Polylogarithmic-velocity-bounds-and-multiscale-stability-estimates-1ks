import KS.Stability.PhysicalSpace.ActualFiniteDeepJointPayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Raw geometric reserve of the actual deep receiving layer. It is
independent of the choice of test and may therefore be kept on the
joint side-weighted test without counting another material fraction. -/
theorem actual_receiving_deep_geometry_reserve
    {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
    (p s₀ t x V a κ : ℝ) (hV : 0<V) (hL : (j.L : ℝ)=V)
    (hθ : j.θ=V^(-2/3-a))
    (hDeep : j.age*V^(2-κ)/2≤j.bareObservation p s₀ t x) :
    V^(4/3-a-2*κ)/64≤j.θ/2*j.observedGeometry p s₀ t x := by
  let h := j.age
  have hh : 0<h := j.hAge
  have hL₀ : 0<(j.L : ℝ) := hL.symm ▸ hV
  have hP : 0<h*V^(2-κ)/2 := by positivity
  have HG := finiteClippedEnvelopeGeometry_of_deep_gap j.hab j.huv j.hAge
    hL₀ hP j.spaceLip hDeep
  have H : (h*V^(2-κ)/2)^2/(8*h^2*V^2)≤j.observedGeometry p s₀ t x := by
    have H := HG.1
    rw [hL] at H
    exact H
  have hpow : (V^(2-κ))^2=V^(4-2*κ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hV.le]
    congr 1
    norm_num
    ring
  have hratio : (h*V^(2-κ)/2)^2/(8*h^2*V^2)=V^(2-2*κ)/32 := by
    calc
      _ = ((V^(2-κ))^2/V^2)/32 := by
        field_simp [hh.ne',hV.ne']
        ring
      _ = _ := by
        rw [hpow,←Real.rpow_natCast V 2,←Real.rpow_sub hV]
        congr 2
        norm_num
        ring
  have E : (j.θ/2)*(V^(2-2*κ)/32)=V^(4/3-a-2*κ)/64 := by
    rw [hθ]
    calc
      _ = (V^(-2/3-a)*V^(2-2*κ))/64 := by ring
      _ = _ := by
        rw [←Real.rpow_add hV]
        congr 2
        ring
  rw [hratio] at H
  rw [←E]
  exact mul_le_mul_of_nonneg_left H (by rw [hθ]; positivity)


end KS.Stability
