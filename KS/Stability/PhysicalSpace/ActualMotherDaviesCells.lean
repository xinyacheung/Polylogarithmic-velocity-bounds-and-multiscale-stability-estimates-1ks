import KS.Stability.PhysicalSpace.ActualMotherDaviesPair
import KS.Stability.Estimates.CellBlockDual

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Physical half-open grid, pulled back into the reference mother interval.
The measure cellMeasure performs the actual clipping to (0,1]. At the
terminal time this is the same grid translated by the true mother speed vT. -/
def motherGridCell (left d o L : ℝ) (i : ℤ) : Set ℝ :=
  {y | left+d*y ∈ Ico (o+(i:ℝ)*L) (o+((i:ℝ)+1)*L)}

theorem mother_grid_cell_measurable (left d o L : ℝ) (i : ℤ) :
    MeasurableSet (motherGridCell left d o L i) :=
  measurableSet_Ico.preimage (by fun_prop)

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

theorem actual_mother_davies_cells_pair (hs : 0<s) (hd : 0<d)
    (κ k : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (o L : ℝ) (i j : ℤ) (hne : i≠j) (g : CellL2)
    (hf : ∀ᵐ y ∂cellMeasure,y ∉ motherGridCell left d o L j → f y=0)
    (hg : ∀ᵐ y ∂cellMeasure,y ∉ motherGridCell left d o L i → g y=0) :
    |inner ℝ (W.path ⟨T.val,⟨T.property,le_rfl⟩⟩) g|≤
      Real.exp (129*k^4*T.val/2-κ*L*(((i-j).natAbs:ℝ)-1))*‖f‖*‖g‖ := by
  rcases lt_or_gt_of_ne hne with hij | hij
  · have ha : ((i-j).natAbs:ℝ)=(j:ℝ)-(i:ℝ) := by
      have H : ((i-j).natAbs:ℤ)=j-i := by
        rw [Int.natCast_natAbs,abs_of_neg (sub_neg.mpr hij)]
        omega
      simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun n : ℤ => (n:ℝ)) H
    have HF : ∀ᵐ y ∂cellMeasure,f y≠0 → (-1:ℝ)*(left+d*y)≤ -(o+(j:ℝ)*L) := by
      filter_upwards [hf] with y hy
      intro hz
      have hi : y∈motherGridCell left d o L j := by by_contra hn; exact hz (hy hn)
      have HH := hi.1
      linarith only [HH]
    have HG : ∀ᵐ y ∂cellMeasure,g y≠0 → -(o+((i:ℝ)+1)*L+v*T.val)≤
        (-1:ℝ)*(left+v*T.val+d*y) := by
      filter_upwards [hg] with y hy
      intro hz
      have hi : y∈motherGridCell left d o L i := by by_contra hn; exact hz (hy hn)
      have HH := hi.2.le
      linarith only [HH]
    have H := actual_mother_davies_physical_pair W hs hd κ k (-1)
      (-(o+(j:ℝ)*L)) (-(o+((i:ℝ)+1)*L+v*T.val)) hκ hκk hk (by norm_num) hU g HF HG
    rw [ha]
    convert H using 1; congr 3; ring
  · have ha : ((i-j).natAbs:ℝ)=(i:ℝ)-(j:ℝ) := by
      have H : ((i-j).natAbs:ℤ)=i-j := by
        rw [Int.natCast_natAbs,abs_of_pos (sub_pos.mpr hij)]
      simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun n : ℤ => (n:ℝ)) H
    have HF : ∀ᵐ y ∂cellMeasure,f y≠0 → (1:ℝ)*(left+d*y)≤o+((j:ℝ)+1)*L := by
      filter_upwards [hf] with y hy
      intro hz
      have hi : y∈motherGridCell left d o L j := by by_contra hn; exact hz (hy hn)
      simpa only [one_mul] using hi.2.le
    have HG : ∀ᵐ y ∂cellMeasure,g y≠0 → o+(i:ℝ)*L+v*T.val≤
        (1:ℝ)*(left+v*T.val+d*y) := by
      filter_upwards [hg] with y hy
      intro hz
      have hi : y∈motherGridCell left d o L i := by by_contra hn; exact hz (hy hn)
      have HH := hi.1
      linarith only [HH]
    have H := actual_mother_davies_physical_pair W hs hd κ k 1
      (o+((j:ℝ)+1)*L) (o+(i:ℝ)*L+v*T.val) hκ hκk hk (by norm_num) hU g HF HG
    rw [ha]
    convert H using 1; congr 3; ring

theorem actual_mother_davies_cells (hs : 0<s) (hd : 0<d)
    (κ k : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (o L : ℝ) (i j : ℤ) (hne : i≠j)
    (hf : ∀ᵐ y ∂cellMeasure,y ∉ motherGridCell left d o L j → f y=0) :
    ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..)
      (W.path ⟨T.val,⟨T.property,le_rfl⟩⟩)‖≤
      Real.exp (129*k^4*T.val/2-κ*L*(((i-j).natAbs:ℝ)-1))*‖f‖ := by
  apply cell_block_dual _ _ _ _ (by positivity)
  intro g hg
  exact actual_mother_davies_cells_pair W hs hd κ k hκ hκk hk hU o L i j hne g hf hg

end KS.Stability
