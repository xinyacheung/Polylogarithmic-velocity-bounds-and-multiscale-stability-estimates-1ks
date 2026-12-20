import KS.Stability.PhysicalSpace.SlopeTerminalH2
import KS.Stability.Estimates.PrimitiveNaturalDerivative
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- End of the second adjacent natural subwindow. The price is absolute
times k² in the physical Bessel N₂ norm, for any incoming real L² slope. -/
theorem slope_natural_H2 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ≥0) (hs : 0 < s) (k : ℝ) (hk : 1 ≤ k) (f : realL2Space)
    (hcap : ∀ r ∈ Icc (s:ℝ) ((s:ℝ)+(slopeNaturalLag k).val), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3) :
    let l := slopeNaturalLag k
    ∃ Z : H2, h2ToL2 Z = slopeU φ hφ s l f (terminalTime l) ∧ h2N2 Z ≤ 2000*k^2*‖f‖ := by
  intro l
  obtain ⟨hl,hl₁,h₁,h₃,h₂,hkl,_⟩ := slope_natural_lag k hk
  obtain ⟨Z,hZ,H⟩ := slope_terminal_H2 φ hφ s l hs hl f k hk hcap
  refine ⟨Z,hZ,H.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))⟩
  let x := (16*k)⁻¹
  have hp := zero_lt_one.trans_le hk
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 16*k)
  have he₁ := exp_small_le_three (show (1/4:ℝ)*l.val ≤ 1 by linarith only [hl₁])
  have he₂ := exp_small_le_three (show (1/2:ℝ)*l.val ≤ 1 by linarith only [hl₁])
  have hcost : 29*k^4*l.val ≤ 1 := by rw [mul_assoc,hkl]; norm_num
  have he₃ := exp_small_le_three hcost
  have hxx : x^3 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_right hx₁ hx.le,
    mul_le_mul_of_nonneg_right hx₁ (sq_nonneg x)]
  have hs : (8/3:ℝ)*x^3+32*x ≤ 35*x := by linarith only [hxx,hx.le]
  have hscaled : k^3*x=k^2/16 := by dsimp [x]; field_simp
  have hscale : k^3*((8/3:ℝ)*x^3+32*x) ≤ 35*k^2/16 := by
    have H := mul_le_mul_of_nonneg_left hs (pow_nonneg hp.le 3)
    linarith only [H,hscaled]
  have hmix : Real.exp ((1/2:ℝ)*l.val)*(k^3*((8/3:ℝ)*x^3+32*x))*Real.exp (29*k^4*l.val) ≤
      (3*(35*k^2/16))*3 := by
    have hs₀ : 0 ≤ k^3*((8/3:ℝ)*x^3+32*x) := by positivity
    exact mul_le_mul (mul_le_mul he₂ hscale hs₀ (by norm_num)) he₃ (Real.exp_pos _).le (by positivity)
  have hfree := mul_le_mul_of_nonneg_right he₂ (sq_nonneg (16*k))
  have hks : 1 ≤ k^2 := by nlinarith only [hk,sq_nonneg (k-1)]
  rw [h₂,h₃,h₁]
  change _+Real.exp ((1/2:ℝ)*l.val)*k^3*((8/3:ℝ)*x^3+32*x)*Real.exp (29*k^4*l.val) ≤ _
  linarith only [hmix,hfree,he₁,hks]

end KS.Stability
