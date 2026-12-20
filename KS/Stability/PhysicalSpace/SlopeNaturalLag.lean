import KS.Stability.Estimates.QuarterKernelPair


open scoped NNReal
namespace KS.Stability

/-- One physical natural subwindow; the same lag will be used twice at
the end of the observation, for one derivative and then H² respectively. -/
noncomputable def slopeNaturalLag (k : ℝ) : ℝ≥0 :=
  ⟨((16*k)⁻¹)^4,by positivity⟩

theorem slope_natural_lag (k : ℝ) (hk : 1 ≤ k) :
    let l := (slopeNaturalLag k).val
    0 < l ∧ l ≤ 1 ∧ l^(1/4:ℝ) = (16*k)⁻¹ ∧ l^(3/4:ℝ) = ((16*k)⁻¹)^3 ∧
      l^(-(1/2:ℝ))=(16*k)^2 ∧ k^4*l=(16:ℝ)⁻¹^4 ∧
      4*Real.exp ((1/2:ℝ)*l)*k^3*l^(3/4:ℝ) ≤ 1/2 := by
  intro l
  let x := (16*k)⁻¹
  have hp := zero_lt_one.trans_le hk
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 16*k)
  have hl : 0 < l := pow_pos hx 4
  have hl₁ : l ≤ 1 := by change x^4 ≤ 1; simpa only [one_pow] using pow_le_pow_left₀ hx.le hx₁ 4
  have hr (a : ℝ) : l^a = x^((4:ℝ)*a) := (Real.rpow_natCast_mul hx.le 4 a).symm
  have h₁ : l^(1/4:ℝ) = x := by rw [hr]; norm_num
  have h₃ : l^(3/4:ℝ) = x^3 := by rw [hr]; norm_num
  have h₂ : l^(-(1/2:ℝ)) = (16*k)^2 := by
    rw [hr]; norm_num [x,Real.rpow_neg (by positivity : 0 ≤ (16*k)⁻¹)]; field_simp
  have he : Real.exp ((1/2:ℝ)*l) ≤ 3 := (Real.exp_le_exp.mpr (by linarith only [hl₁] : (1/2:ℝ)*l ≤ 1)).trans (by
    have H := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
    linarith [(abs_le.mp H).2])
  have h₄ : k^4*l=(16:ℝ)⁻¹^4 := by
    change k^4*((16*k)⁻¹)^4=_
    field_simp
  have hK : k^3*x^3=(16:ℝ)⁻¹^3 := by dsimp [x]; field_simp
  refine ⟨hl,hl₁,h₁,h₃,h₂,h₄,?_⟩
  rw [h₃,show 4*Real.exp ((1/2:ℝ)*l)*k^3*x^3=4*Real.exp ((1/2:ℝ)*l)*(k^3*x^3) by ring,hK]
  linarith only [he]

end KS.Stability
