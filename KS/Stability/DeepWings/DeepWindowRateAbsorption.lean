import KS.Stability.DeepWings.DeepColumnGeometricRate

namespace KS.Stability

/-- The four residual rates in v2 §4 can each be paid by one geometric
reserve. The threshold is chosen before the amplitude, the geometry
and the actual residual. -/
theorem deepColumn_window_residual_absorption
    (C a κ c σ : ℝ) (hC : 0 ≤ C)
    (h₀ : 0 < 4/3-a-2*κ) (h₁ : a+2*κ < 4*c/3)
    (h₂ : 2*κ < a) (h₃ : a+2*κ+8*c < 27*σ) :
    ∃ m : ℝ, 1 < m ∧ ∀ V ρ G h : ℝ, m ≤ V → 0 < h →
      (h*V^(2-κ)/2)^2/(8*h^2*V^2) ≤ G →
      ρ ≤ C*(1+V^(4/3-4*c/3)+V^(4/3-2*a)+V^(4/3-27*σ+8*c)) →
      ρ+V^(4/3-a-2*κ)/128 ≤ (V^(-2/3-a)/2)*G := by
  let β := 4/3-a-2*κ
  let δ := min (β/2) (min ((4*c/3-a-2*κ)/2) (min ((a-2*κ)/2) ((27*σ-a-2*κ-8*c)/2)))
  have hδ : 0 < δ := by dsimp [δ,β]; exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hδ₀ : δ ≤ β/2 := min_le_left _ _
  have hδ₁ : δ ≤ (4*c/3-a-2*κ)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ (a-2*κ)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₃ : δ ≤ (27*σ-a-2*κ-8*c)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let m := max 2 ((1+512*C)^(1/δ))
  refine ⟨m, (show (1:ℝ) < 2 by norm_num).trans_le (le_max_left _ _),?_⟩
  intro V ρ G h hm hh hG hρ
  have hV : 1 ≤ V := (show (1:ℝ) ≤ 2 by norm_num).trans ((le_max_left _ _).trans hm)
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hS (i : ℝ) (hi : i ≤ β-δ) : V^i ≤ V^(β-δ) :=
    Real.rpow_le_rpow_of_exponent_le hV hi
  have hzero : (1:ℝ) ≤ V^(β-δ) := by
    rw [← Real.rpow_zero V]
    exact hS 0 (by dsimp only [β] at hδ₀ ⊢; linarith only [hδ₀,h₀])
  have hP₁ := hS (4/3-4*c/3) (by dsimp only [β]; linarith only [hδ₁,h₁])
  have hP₂ := hS (4/3-2*a) (by dsimp only [β]; linarith only [hδ₂,h₂])
  have hP₃ := hS (4/3-27*σ+8*c) (by dsimp only [β]; linarith only [hδ₃,h₃])
  have hSmall : 512*C ≤ V^δ := by
    have H := Real.rpow_le_rpow (show 0 ≤ (1+512*C)^(1/δ) by positivity)
      ((le_max_right 2 _).trans hm) hδ.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1+512*C),one_div,mul_comm (δ⁻¹) δ,
      mul_inv_cancel₀ hδ.ne',Real.rpow_one] at H
    linarith only [H]
  have hρ' : ρ ≤ V^β/128 := calc
    _ ≤ C*(1+V^(4/3-4*c/3)+V^(4/3-2*a)+V^(4/3-27*σ+8*c)) := hρ
    _ ≤ C*(4*V^(β-δ)) := mul_le_mul_of_nonneg_left (by linarith only [hzero,hP₁,hP₂,hP₃]) hC
    _ = (512*C)*V^(β-δ)/128 := by ring
    _ ≤ V^δ*V^(β-δ)/128 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSmall (by positivity)) (by norm_num)
    _ = _ := by rw [← Real.rpow_add hVpos,show δ+(β-δ)=β by ring]
  have H := deepColumn_geometric_rate (a := a) hh hVpos hG
  change V^β/64 ≤ _ at H
  change ρ+V^β/128 ≤ _
  linarith only [hρ',H]


end KS.Stability
