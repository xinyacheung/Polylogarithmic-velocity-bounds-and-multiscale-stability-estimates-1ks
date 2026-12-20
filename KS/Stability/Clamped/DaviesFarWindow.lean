import KS.Stability.Clamped.DaviesPhysicalCells

open Set Filter MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- Uniform throughout the nominal window and all its shorter prefixes.
Only the auxiliary propagation uses the amplitude k³. -/
theorem davies_far_window (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k Q : ℝ) (hk : 1 ≤ k) (hQ₀ : 0 ≤ Q)
    (hM : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (hQ : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q*k^4)
    (o W : ℝ) (hW : 0 < W) (hwidth : 2*(53+Q)*k^3*(T : ℝ) ≤ W)
    (i j : ℤ) (hfar : 2 ≤ (i-j).natAbs) (t : TimeInterval T) (f : realL2Space) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    (∀ᵐ x ∂volume, x ∉ S j → f.val x = 0) →
      ‖blockProjection (S i) measurableSet_Ico (windowU φ hφ s T hs f t)‖ ≤
        (Real.sqrt 2 * Real.exp (-(k*W)*(((i-j).natAbs : ℝ)-1)/4))*‖f‖ := by
  intro S hf
  have hn : i ≠ j := by rintro rfl; simp at hfar
  have hsub : Icc (s : ℝ) ((s : ℝ)+t) ⊆ Icc (s : ℝ) ((s : ℝ)+T) :=
    Icc_subset_Icc le_rfl (add_le_add_right t.property.2 _)
  have H := davies_physical_cells φ hφ s T hs t k Q hk hQ₀
    (fun r hr => hM r (hsub hr)) (fun r hr => hQ r (hsub hr)) o W hW i j hn f hf
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have hK := zero_lt_one.trans_le hk
  have hN : (2 : ℝ) ≤ (i-j).natAbs := by exact_mod_cast hfar
  have hscale := mul_le_mul_of_nonneg_left hwidth hK.le
  have htime := mul_le_mul_of_nonneg_left t.property.2 (show 0 ≤ (53+Q)*k^4 by positivity)
  have hcost := mul_le_mul_of_nonneg_left (show 1 ≤ ((i-j).natAbs : ℝ)-1 by linarith)
    (mul_nonneg hK.le hW.le)
  linarith only [hscale,htime,hcost]

end KS.Stability