import KS.Stability.Localization.InteractionNaturalPrices
namespace KS.Stability
/-- Uniform cubic price after far-mean and space-time Cauchy. -/
theorem local_interaction_cubic_scale {B T S K : ℝ} (bp : 0<B) (tp : 0≤T) (_sp : 0≤S)
    (ht : T≤B^(3/2:ℝ))
    (raw : K≤2*Real.sqrt ((B/32)⁻¹)*T+4*Real.sqrt T*Real.sqrt (Real.sqrt B*S)) :
    B⁻¹*K≤12+4*Real.sqrt S := by
  let Z := Real.sqrt B
  have zp : 0<Z := Real.sqrt_pos.mpr bp
  have zsq : Z^2=B := Real.sq_sqrt bp.le
  have z3 : Z^3=B^(3/2:ℝ) := by
    dsimp [Z]; rw [Real.sqrt_eq_rpow,←Real.rpow_natCast (B^(1/2:ℝ)) 3,←Real.rpow_mul bp.le]; norm_num
  have avg : Real.sqrt ((B/32)⁻¹)≤6/Z := by
    apply (Real.sqrt_le_iff).mpr; refine ⟨by positivity,?_⟩
    rw [div_pow,zsq]; rw [show (B/32)⁻¹=32/B by field_simp]
    exact div_le_div_of_nonneg_right (by norm_num) bp.le
  have time := ht.trans_eq z3.symm
  have mixed : Real.sqrt T*Real.sqrt (Real.sqrt B*S)≤B*Real.sqrt S := by
    have H := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right time zp.le)
    rw [show Z^3*Z=(Z^2)^2 by ring,Real.sqrt_sq (sq_nonneg Z),zsq] at H
    rw [Real.sqrt_mul (Real.sqrt_nonneg B),←mul_assoc,←Real.sqrt_mul tp]
    exact mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg _)
  have low := (mul_le_mul_of_nonneg_right avg tp).trans (mul_le_mul_of_nonneg_left time (by positivity : 0≤6/Z))
  have eq : (6/Z)*Z^3=6*B := by rw [←zsq]; field_simp [zp.ne']
  rw [eq] at low
  calc B⁻¹*K≤B⁻¹*(12*B+4*(B*Real.sqrt S)) := mul_le_mul_of_nonneg_left (by nlinarith only [raw,low,mixed]) (inv_nonneg.mpr bp.le)
       _=_ := by field_simp [bp.ne']
end KS.Stability
