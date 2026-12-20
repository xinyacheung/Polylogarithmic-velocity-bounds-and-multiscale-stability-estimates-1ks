import KS.Stability.Localization.InteractionTimePrice
namespace KS.Stability
/-- Uniform time-only residual on the fixed natural parent history. -/
theorem local_interaction_natural_prices {B T ε : ℝ} (hB : 1≤B) (ht : T≤B^(3/2:ℝ))
    (ep : 0≤ε) (small : ε*B^(3/4:ℝ)≤1) :
    T*(B⁻¹^4+ε^2)≤2 := by
  have bp := zero_lt_one.trans_le hB
  have iv : B⁻¹^4=B^(-(4:ℝ)) := by rw [Real.rpow_neg bp.le]; norm_num
  have bounded : B^(3/2:ℝ)*B⁻¹^4≤1 := by
    rw [iv,←Real.rpow_add bp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hB (by norm_num)
  have he : T*ε^2≤1 := by
    apply (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans
    have eq : B^(3/2:ℝ)*ε^2=(ε*B^(3/4:ℝ))^2 := by
      rw [mul_pow,←Real.rpow_natCast (B^(3/4:ℝ)) 2,←Real.rpow_mul bp.le]
      norm_num; ring
    rw [eq]
    have p : 0≤ε*B^(3/4:ℝ) := mul_nonneg ep (Real.rpow_nonneg bp.le _)
    nlinarith only [mul_le_mul small small p zero_le_one]
  have hb := (mul_le_mul_of_nonneg_right ht (pow_nonneg (inv_nonneg.mpr bp.le) 4)).trans bounded
  nlinarith only [he,hb]
end KS.Stability