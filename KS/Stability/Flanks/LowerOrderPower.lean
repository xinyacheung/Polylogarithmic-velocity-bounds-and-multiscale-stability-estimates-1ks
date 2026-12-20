import KS.Stability.Flanks.GateReferenceSum
open Set MeasureTheory Filter
namespace KS.Stability

/-- After reserving curvature, the unfitted cutoff commutators, the
lower-order wave defect and the ordinary weighted residual mass
all lie below the counted variance scale, using only the coarse jet. -/
theorem macro_flank_lower_order_power {V rad : ℝ} (V1 : 1≤V) (rp : 1≤rad)
    (rs : rad≤V^(1/2:ℝ)) {C₁ C₂ C₃ C₄ : ℝ} (p₁ : 0≤C₁) (p₂ : 0≤C₂)
    (p₃ : 0≤C₃) (p₄ : 0≤C₄) :
    C₁*(V^(4/3:ℝ))^2*rad⁻¹ + C₂*V^2*(rad⁻¹)^3 + C₃*V*V^(4/3:ℝ) + C₄*V^2*rad
      ≤(C₁+C₂+C₃+C₄)*V^(3-2/24000:ℝ) := by
  have vp:=zero_lt_one.trans_le V1
  have ri:=inv_le_one_of_one_le₀ rp
  have ri3 : (rad⁻¹)^3≤1:=pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans rp)) ri
  have lift (d : ℝ) (hd : d≤3-2/24000) := Real.rpow_le_rpow_of_exponent_le V1 hd
  have first : (V^(4/3:ℝ))^2*rad⁻¹≤V^(3-2/24000:ℝ):=by
    apply (mul_le_of_le_one_right (sq_nonneg _) ri).trans
    rw [←Real.rpow_mul_natCast vp.le]
    exact lift _ (by norm_num)
  have second : V^2*(rad⁻¹)^3≤V^(3-2/24000:ℝ):=by
    apply (mul_le_of_le_one_right (sq_nonneg _) ri3).trans
    rw [←Real.rpow_natCast V 2];exact lift _ (by norm_num)
  have third : V*V^(4/3:ℝ)≤V^(3-2/24000:ℝ):=by
    conv_lhs => lhs;rw [←Real.rpow_one V]
    rw [←Real.rpow_add vp];exact lift _ (by norm_num)
  have fourth : V^2*rad≤V^(3-2/24000:ℝ):=by
    apply (mul_le_mul_of_nonneg_left rs (sq_nonneg V)).trans
    rw [←Real.rpow_natCast V 2,←Real.rpow_add vp];exact lift _ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left first p₁,mul_le_mul_of_nonneg_left second p₂,
    mul_le_mul_of_nonneg_left third p₃,mul_le_mul_of_nonneg_left fourth p₄]

theorem macro_flank_physical_rad_small {V : ℝ} (V1 : 1≤V) :
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    h*V*V^(1/12000:ℝ)≤V^(1/2:ℝ) := by
  intro h
  have vp:=zero_lt_one.trans_le V1
  dsimp only [h]
  rw [←Real.rpow_mul_natCast vp.le,←Real.rpow_add vp]
  conv_lhs => lhs;rhs;rw [←Real.rpow_one V]
  rw [←Real.rpow_add vp,←Real.rpow_add vp]
  exact Real.rpow_le_rpow_of_exponent_le V1 (by norm_num)
end KS.Stability
