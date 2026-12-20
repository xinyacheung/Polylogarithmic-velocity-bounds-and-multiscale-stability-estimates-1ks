import KS.Stability.SeparatedScales.ForwardPhaseGateSlice
import KS.Stability.Flanks.JumpChartSelection
open Set Filter MeasureTheory
namespace KS.Stability.ForwardPhase
open RitzModeLedger
theorem chart_price_sum {φ:H1} {hφ} {j:PhysicalFiniteHeightLayer φ hφ} (w:MacroFlankGateChart j)
    {h B P f g K τ:ℝ} (v1:1≤w.V) (kr:0≤K) (rv:w.rad≤w.V) (ml mr:ℝ→ℝ):
    K*w.rad*w.V^(2-2/24000:ℝ)+B*w.V^(3-2/24000:ℝ)+
      P*(w.V/w.rad)*(w.spike h ml mr τ+(12*36^2)*w.rad*(w.V^(1-1/24000:ℝ))^2)+
      w.price h f g ml mr τ≤w.price h (K+B+P*(12*36^2)+f) (P+g) ml mr τ:=by
  have vp:=zero_lt_one.trans_le v1
  have ex:(w.V^(1-1/24000:ℝ))^2=w.V^(2-2/24000:ℝ):=by rw [←Real.rpow_mul_natCast vp.le];congr 1;norm_num
  have ex₁:w.V*w.V^(2-2/24000:ℝ)=w.V^(3-2/24000:ℝ):=by
    conv_lhs=>lhs;rw [←Real.rpow_one w.V]
    rw [←Real.rpow_add vp];congr 1;norm_num
  have rank:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rv kr) (Real.rpow_nonneg vp.le (2-2/24000:ℝ))
  rw [mul_assoc K w.V,ex₁] at rank
  refine (add_le_add (add_le_add (add_le_add rank le_rfl) le_rfl) le_rfl).trans_eq ?_
  unfold MacroFlankGateChart.price
  rw [ex,←ex₁];field_simp [w.rp.ne'];ring
end KS.Stability.ForwardPhase
