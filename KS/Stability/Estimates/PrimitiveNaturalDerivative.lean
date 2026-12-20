import KS.Stability.Estimates.PrimitiveSmoothingStep
import KS.Stability.PhysicalSpace.SlopeNaturalLag
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

theorem exp_small_le_three {x : ℝ} (h : x ≤ 1) : Real.exp x ≤ 3 := by
  refine (Real.exp_le_exp.mpr h).trans ?_
  have H := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
  linarith [(abs_le.mp H).2]

/-- End of the first natural subwindow. It costs only one power of k
times the physical L² primitive mass at the beginning of that subwindow. -/
theorem primitive_natural_derivative (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ≥0) (hs : 0 < s) (k : ℝ) (hk : 1 ≤ k) (p : H1)
    (P : C(TimeInterval (slopeNaturalLag k),H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s (slopeNaturalLag k) p P)
    (hM : ∀ t : TimeInterval (slopeNaturalLag k), ∀ x, |physicalKSHeightSlope φ hφ ((s:ℝ)+t.val) x| ≤ k^3) :
    ‖h1D1 (P (terminalTime (slopeNaturalLag k)))‖ ≤ 192*k*‖h1ToL2 p‖ := by
  let l := slopeNaturalLag k
  obtain ⟨hl,hl₁,h₁,_,_,_,hsmall⟩ := slope_natural_lag k hk
  have H := primitive_smoothing_step φ hφ s l hs p P hP (k^3) hM hsmall (terminalTime l)
  change l.val^(1/4:ℝ)*‖h1D1 (P (terminalTime l))‖ ≤ 4*Real.exp ((1/2:ℝ)*l.val)*‖h1ToL2 p‖ at H
  rw [h₁] at H
  have he := exp_small_le_three (show (1/2:ℝ)*l.val ≤ 1 by linarith only [hl₁])
  have hp : 0 < 16*k := by linarith
  have H₁ := mul_le_mul_of_nonneg_left H hp.le
  rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at H₁
  refine H₁.trans ?_
  have HH := mul_le_mul_of_nonneg_right he (mul_nonneg hp.le (norm_nonneg (h1ToL2 p)))
  linarith only [HH]

end KS.Stability
