import KS.Stability.PhysicalSpace.ActualMotherDaviesCells

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- One genuine gap pays the time growth once; every remaining gap retains
the geometric half factor. No per-cell duplication of the time rate occurs. -/
theorem davies_far_half_rate (R K : ℝ) (n : ℕ)
    (hR : 0≤R) (hn : 2≤n) (hK : R+Real.log 2≤K) :
    Real.exp (R-K*((n:ℝ)-1))≤(1/2:ℝ)^(n-1) := by
  have hcast : (n:ℝ)-1=((n-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  have hN : 1≤((n-1:ℕ):ℝ) := by exact_mod_cast (show 1≤n-1 by omega)
  have H := mul_le_mul_of_nonneg_right hK (show 0≤((n-1:ℕ):ℝ) by positivity)
  have HR := mul_le_mul_of_nonneg_left hN hR
  rw [hcast]
  calc
    _ ≤ Real.exp (((n-1:ℕ):ℝ)*(-Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [H,HR]
    _ = _ := by
      rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
      norm_num

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- The actual, clipped, half-open mother grid has the geometric far-block
receipt. Source and receiver share this ONE real forward path and the true
terminal endpoint; the grid at the terminal moves by vT. -/
theorem actual_mother_far_cells (hs : 0<s) (hd : 0<d)
    (κ k : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (o L : ℝ) (hgap : 129*k^4*T.val/2+Real.log 2≤κ*L)
    (i j : ℤ) (hfar : 2≤(i-j).natAbs)
    (hf : ∀ᵐ y ∂cellMeasure,y ∉ motherGridCell left d o L j → f y=0) :
    ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..)
      (W.path ⟨T.val,⟨T.property,le_rfl⟩⟩)‖≤(1/2:ℝ)^((i-j).natAbs-1)*‖f‖ := by
  have hne : i≠j := by rintro rfl; simp at hfar
  have H := actual_mother_davies_cells W hs hd κ k hκ hκk hk hU o L i j hne hf
  have HE := davies_far_half_rate (129*k^4*T.val/2) (κ*L) (i-j).natAbs
    (by have hT : 0≤T.val := T.property; positivity) hfar hgap
  exact H.trans (mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using HE) (norm_nonneg _))

theorem mother_grid_block_support (left d o L : ℝ) (i : ℤ) (p : CellL2) :
    ∀ᵐ y ∂cellMeasure,y ∉ motherGridCell left d o L i →
      cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) p y=0 := by
  filter_upwards [cell_block_ae (motherGridCell left d o L i)
    (mother_grid_cell_measurable ..) p] with y hy hn
  exact hy.trans (Set.indicator_of_notMem hn _)

theorem mother_grid_block_norm (left d o L : ℝ) (i : ℤ) (p : CellL2) :
    ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) p‖≤‖p‖ := by
  have H : ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) p‖≤1*‖p‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [cell_block_ae (motherGridCell left d o L i)
      (mother_grid_cell_measurable ..) p] with y hy
    rw [hy]
    by_cases hi : y∈motherGridCell left d o L i
    · simp only [Set.indicator_of_mem hi,one_mul,le_refl]
    · simp only [Set.indicator_of_notMem hi,norm_zero,one_mul,norm_nonneg]
  simpa only [one_mul] using H

/-- Source clipping is the actual L² indicator projection as well. This
corollary takes the real evolution whose initial datum is that projection. -/
theorem actual_mother_far_projected (o L : ℝ) (i j : ℤ) (p : CellL2)
    (Z : ClampedEvolution φ hφ s (affineWall T left v)
      (ContinuousMap.const (TimeInterval T) d) v 0 M
      (cellBlock (motherGridCell left d o L j) (mother_grid_cell_measurable ..) p))
    (hs : 0<s) (hd : 0<d) (κ k : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (hgap : 129*k^4*T.val/2+Real.log 2≤κ*L) (hfar : 2≤(i-j).natAbs) :
    ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..)
      (Z.path ⟨T.val,⟨T.property,le_rfl⟩⟩)‖≤(1/2:ℝ)^((i-j).natAbs-1)*‖p‖ := by
  have H := actual_mother_far_cells Z hs hd κ k hκ hκk hk hU o L hgap i j hfar
    (mother_grid_block_support left d o L j p)
  exact H.trans (mul_le_mul_of_nonneg_left (mother_grid_block_norm left d o L j p) (by positivity))

end KS.Stability
