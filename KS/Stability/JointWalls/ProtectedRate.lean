import KS.Stability.JointWalls.StoppedShellPrice
open Set MeasureTheory
namespace KS.Stability
/-- Convert all protected shell costs to the physical Davies rate. The
stopped amplitude enters only through k³ = 2V. -/
theorem joint_wall_protected_rate {V k β a κ C F K : ℝ} (hV : 1≤V) (hk : 1≤k)
    (amp : k^3=2*V) (tilt : |β|≤k) (ha : 0≤a) (hκ : 0≤κ) (hC : 0≤C) (hF : 0≤F)
    (hK : 0≤K) (feet : K≤V) :
    4+V^(4/3-a-2*κ)/256+(3/2:ℝ)*C*V^(4/3:ℝ)+4104*β^4+F*K^2*V^(-2/3-a)+k^4 ≤
      (4110+2*C+F)*k^4 := by
  have v0 : 0<V := zero_lt_one.trans_le hV
  have k0 : 0≤k := zero_le_one.trans hk
  have q : V^(4/3:ℝ)≤k^4 := by
    have H := Real.rpow_le_rpow v0.le (show V≤k^3 by linarith only [amp,v0]) (by norm_num : (0:ℝ)≤4/3)
    rw [←Real.rpow_natCast_mul k0,show (3:ℕ)*(4/3:ℝ)=4 by norm_num] at H
    exact H.trans_eq (Real.rpow_natCast k 4)
  have ve := (Real.rpow_le_rpow_of_exponent_le hV (show 4/3-a-2*κ≤(4/3:ℝ) by linarith only [ha,hκ])).trans q
  have kt : β^4≤k^4 := by simpa only [←abs_pow,abs_of_nonneg (show 0≤β^4 by positivity)] using pow_le_pow_left₀ (abs_nonneg β) tilt 4
  have f : K^2*V^(-2/3-a)≤k^4 := by
    calc
      _ ≤ V^2*V^(-2/3-a) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK feet 2) (Real.rpow_nonneg v0.le _)
      _ = V^(4/3-a) := by rw [←Real.rpow_natCast,←Real.rpow_add v0]; congr 1; norm_num; ring
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hV (show 4/3-a≤(4/3:ℝ) by linarith only [ha])).trans q
  have k1 : 1≤k^4 := one_le_pow₀ hk
  nlinarith only [k1,ve,kt,mul_le_mul_of_nonneg_left q hC,mul_le_mul_of_nonneg_left f hF,
    mul_nonneg hC (pow_nonneg k0 4)]
end KS.Stability