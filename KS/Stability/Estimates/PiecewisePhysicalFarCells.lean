import KS.Stability.Estimates.PiecewisePhysicalEndpointPair
import KS.Stability.PhysicalSpace.ActualMotherFarCells
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The source and receiver use their own actual wall chart and the same
moving physical grid.  Each far gap pays the time price once. -/
theorem piecewise_physical_far_cells {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {M : ℝ} {L R : ℝ → ℝ} {a b : ℝ} {S : WallOp} (flow : WallFlow φ hφ M L R a b S)
    (o u κ k d : ℝ) (hk : 1≤k) (hκ : 0≤κ) (hκk : κ≤k) (ha : 0<a) (hab : a≤b)
    (hw : ∀ t∈Icc a b,L t<R t)
    (hU : ∀ t∈Icc a b,∀ x∈Icc (L t) (R t), |physicalKSHeightSlope φ hφ t x-u|≤k^3)
    (hgap : 129*k^4*(b-a)/2+Real.log 2≤κ*d)
    (i j : ℤ) (hfar : 2≤(i-j).natAbs) (f : CellL2)
    (hf : ∀ᵐ y ∂cellMeasure,y∉motherGridCell (L a) (R a-L a) (o+u*a) d j → f y=0) :
    ‖cellBlock (motherGridCell (L b) (R b-L b) (o+u*b) d i) (mother_grid_cell_measurable ..) (S f)‖≤
      (1/2:ℝ)^((i-j).natAbs-1)*‖f‖ := by
  let G := fun t => motherGridCell (L t) (R t-L t) (o+u*t) d
  let P := fun t y => L t+(R t-L t)*y-o-u*t
  have limits {n : ℤ} {t y : ℝ} (h : y∈G t n) : n*d≤P t y ∧ P t y≤((n:ℝ)+1)*d := by
    change o+u*t+n*d≤L t+(R t-L t)*y ∧ L t+(R t-L t)*y<o+u*t+((n:ℝ)+1)*d at h
    dsimp [P]; constructor <;> linarith only [h.1,h.2]
  let E := 129*k^4*(b-a)/2
  have rate := davies_far_half_rate E (κ*d) (i-j).natAbs
    (by dsimp [E]; exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) (by norm_num)) hfar hgap
  apply cell_block_dual _ _ _ _ (by positivity)
  intro g hg
  have F : ∀ᵐ y ∂cellMeasure,f y≠0 → (j:ℝ)*d≤P a y ∧ P a y≤((j:ℝ)+1)*d :=
    hf.mono fun y hy hz => limits (Classical.byContradiction fun hn => hz (hy hn))
  have H : ∀ᵐ y ∂cellMeasure,g y≠0 → (i:ℝ)*d≤P b y ∧ P b y≤((i:ℝ)+1)*d :=
    hg.mono fun y hy hz => limits (Classical.byContradiction fun hn => hz (hy hn))
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate (norm_nonneg f)) (norm_nonneg g))
  have ne : i≠j := by rintro rfl; simp at hfar
  rcases lt_or_gt_of_ne ne with hij | hij
  · have Z := piecewise_physical_endpoint_pair flow o u (-κ) k (-(κ*((j:ℝ)*d))) (-(κ*(((i:ℝ)+1)*d)))
      hk (by simpa only [abs_neg,abs_of_nonneg hκ] using hκk) ha hw hU f g
      (F.mono fun y hy hz => by simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left (hy hz).1 hκ))
      (H.mono fun y hy hz => by simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left (hy hz).2 hκ))
    have cast : ((i-j).natAbs:ℝ)=(j:ℝ)-i := by
      have hh : ((i-j).natAbs:ℤ)=j-i := by rw [Int.natCast_natAbs,abs_of_neg (sub_neg.mpr hij)]; omega
      simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun z : ℤ => (z:ℝ)) hh
    rw [cast]; convert Z using 1; congr 3; dsimp [E]; ring
  · have Z := piecewise_physical_endpoint_pair flow o u κ k (κ*(((j:ℝ)+1)*d)) (κ*((i:ℝ)*d))
      hk (by simpa only [abs_of_nonneg hκ] using hκk) ha hw hU f g
      (F.mono fun _ hy hz => mul_le_mul_of_nonneg_left (hy hz).2 hκ)
      (H.mono fun _ hy hz => mul_le_mul_of_nonneg_left (hy hz).1 hκ)
    have cast : ((i-j).natAbs:ℝ)=(i:ℝ)-j := by
      have hh : ((i-j).natAbs:ℤ)=i-j := by rw [Int.natCast_natAbs,abs_of_pos (sub_pos.mpr hij)]
      simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun z : ℤ => (z:ℝ)) hh
    rw [cast]; convert Z using 1; congr 3; dsimp [E]; ring
end KS.Stability