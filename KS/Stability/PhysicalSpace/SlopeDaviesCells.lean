import KS.Stability.PhysicalSpace.SlopeDaviesPropagation
import KS.Stability.Clamped.DaviesCellGeometry
open MeasureTheory Set
open scoped NNReal
namespace KS.Stability

/-- Sharp real L² source and receiver cells for the true conservative
propagator. The sigmoid uses unit slope in either orientation. -/
theorem slope_davies_cells (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (t : TimeInterval T) (k : ℝ) (hk : 1 ≤ k)
    (hcap : ∀ r ∈ Icc (s:ℝ) ((s:ℝ)+t.val), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (o W : ℝ) (hW : 0 < W) (i j : ℤ) (hne : i ≠ j) (f : realL2Space) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    (∀ᵐ x ∂volume, x ∉ S j → f.val x = 0) →
      ‖blockProjection (S i) measurableSet_Ico (slopeU φ hφ s T f t)‖ ≤
        (Real.sqrt 2 * Real.exp (29*k^4*t.val-W*(((i-j).natAbs:ℝ)-1)/2))*‖f‖ := by
  intro S hf
  let d := W*(((i-j).natAbs:ℝ)-1)
  obtain ⟨m,z,hm,hl,hr⟩ := davies_cell_geometry o W 1 hW zero_lt_one i j hne
  let ψ := fun x => (Real.sqrt (daviesWeight m z x) : ℂ)
  obtain ⟨hψ,hbounds⟩ := davies_sqrt_weight m z
  let U := slopeU φ hφ s T
  let D := Real.exp (29*k^4*t.val)
  have H (a : HeightData) : ‖weightMul ψ hψ (U (realHeightTrace a) t)‖ ≤
      D*‖weightMul ψ hψ (h1ToL2 a.val)‖ := slope_davies_propagation φ hφ s T hs (realHeightTrace a) t m z k hm hk hcap
  have H' := weighted_cell_decay U t ψ hψ D (Real.sqrt 2) (Real.exp (-d/2))
    (Real.exp_pos _).le (Real.sqrt_nonneg _) H (S i) (S j) measurableSet_Ico
    (.of_forall fun x hx => (hbounds x).1 (hl x hx))
    (.of_forall fun x hx => (hbounds x).2 d (by simpa only [one_mul,d] using hr x hx)) f hf
  dsimp only [D,d] at H'
  rw [mul_assoc (Real.sqrt 2),← Real.exp_add] at H'
  convert H' using 1; ring_nf

theorem slope_far_window (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k : ℝ) (hk : 1 ≤ k)
    (hcap : ∀ r ∈ Icc (s:ℝ) ((s:ℝ)+T.val), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (o W : ℝ) (hW : 0 < W) (hwidth : 116*k^4*T.val ≤ W) (i j : ℤ) (hfar : 2 ≤ (i-j).natAbs)
    (t : TimeInterval T) (f : realL2Space) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    (∀ᵐ x ∂volume, x ∉ S j → f.val x = 0) →
      ‖blockProjection (S i) measurableSet_Ico (slopeU φ hφ s T f t)‖ ≤
        (Real.sqrt 2 * Real.exp (-W*(((i-j).natAbs:ℝ)-1)/4))*‖f‖ := by
  intro S hf
  have hn : i ≠ j := by rintro rfl; simp at hfar
  have h := slope_davies_cells φ hφ s T hs t k hk
    (fun r hr => hcap r ⟨hr.1,hr.2.trans (add_le_add_right t.property.2 _)⟩) o W hW i j hn f hf
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)) (norm_nonneg _))
  have hd : (2:ℝ) ≤ (i-j).natAbs := by exact_mod_cast hfar
  have hw := mul_le_mul_of_nonneg_left (show 1 ≤ ((i-j).natAbs:ℝ)-1 by linarith) hW.le
  have ht := mul_le_mul_of_nonneg_left t.property.2 (show 0 ≤ 116*k^4 by positivity)
  have hsum : 116*k^4*t.val ≤ W*(((i-j).natAbs:ℝ)-1) := (ht.trans hwidth).trans (by simpa only [mul_one] using hw)
  linear_combination (norm := (ring_nf; norm_num)) (1/4:ℝ)*hsum

end KS.Stability
