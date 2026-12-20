import KS.Stability.Estimates.SignedMacroSchur
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem signed_macro_far_cells (Ba Bb : C(ℝ,ℝ)) (S : WallOp) (L R : ℝ → ℝ)
    (a b o u κ d E gain : ℝ) (hκ : 0≤κ) (hE : 0≤E+gain) (hgap : E+gain+Real.log 2≤κ*d) :
    let tilt := fun (γ t : ℝ) => (⟨fun y : ℝ => γ*(L t+(R t-L t)*y-o-u*t),by fun_prop⟩ : C(ℝ,ℝ))
    (∀ γ,γ=κ ∨ γ= -κ → ∀ g : CellL2,‖ancestorExp (Ba-tilt γ a) (S.adjoint g)‖≤
      Real.exp E*‖ancestorExp (Bb-tilt γ b) g‖) →
    ∀ (i j : ℤ),2≤(i-j).natAbs → ∀ f : CellL2,
    (∀ᵐ y ∂cellMeasure,y∉motherGridCell (L a) (R a-L a) (o+u*a) d j → f y=0) →
    ‖cellBlock (motherGridCell (L b) (R b-L b) (o+u*b) d i) (mother_grid_cell_measurable ..)
      (jointWallConjugatedFlow Ba Bb S f)‖≤Real.exp (-gain)*(1/2:ℝ)^((i-j).natAbs-1)*‖f‖ := by
  intro tilt flow i j hfar f hf
  let G := fun t => motherGridCell (L t) (R t-L t) (o+u*t) d
  let P := fun t y => L t+(R t-L t)*y-o-u*t
  have limits {n : ℤ} {t y : ℝ} (h : y∈G t n) : n*d≤P t y ∧ P t y≤((n:ℝ)+1)*d := by
    change o+u*t+n*d≤L t+(R t-L t)*y ∧ L t+(R t-L t)*y<o+u*t+((n:ℝ)+1)*d at h
    dsimp [P]; constructor <;> linarith only [h.1,h.2]
  have rate := signed_macro_davies_decay hE hgap (i-j).natAbs hfar
  apply cell_block_dual _ _ _ _ (by positivity)
  intro g hg
  have F : ∀ᵐ y ∂cellMeasure,f y≠0 → (j:ℝ)*d≤P a y ∧ P a y≤((j:ℝ)+1)*d :=
    hf.mono fun y hy hz => limits (Classical.byContradiction fun hn => hz (hy hn))
  have H : ∀ᵐ y ∂cellMeasure,g y≠0 → (i:ℝ)*d≤P b y ∧ P b y≤((i:ℝ)+1)*d :=
    hg.mono fun y hy hz => limits (Classical.byContradiction fun hn => hz (hy hn))
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate (norm_nonneg f)) (norm_nonneg g))
  have ne : i≠j := by rintro rfl; simp at hfar
  rcases lt_or_gt_of_ne ne with hij | hij
  · have Z := joint_wall_weighted_far_pair Ba Bb (tilt (-κ) a) (tilt (-κ) b) S E (-(κ*((j:ℝ)*d))) (-(κ*(((i:ℝ)+1)*d)))
      (flow (-κ) (Or.inr rfl)) f g
      (F.mono fun y hy hz => by change -κ*P a y≤_; simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left (hy hz).1 hκ))
      (H.mono fun y hy hz => by change _≤ -κ*P b y; simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left (hy hz).2 hκ))
    have cast : ((i-j).natAbs:ℝ)=(j:ℝ)-i := by
      have hh : ((i-j).natAbs:ℤ)=j-i := by rw [Int.natCast_natAbs,abs_of_neg (sub_neg.mpr hij)]; omega
      simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun z : ℤ => (z:ℝ)) hh
    rw [cast]; convert Z using 1; congr 3; ring
  · have Z := joint_wall_weighted_far_pair Ba Bb (tilt κ a) (tilt κ b) S E (κ*(((j:ℝ)+1)*d)) (κ*((i:ℝ)*d))
      (flow κ (Or.inl rfl)) f g
      (F.mono fun _ hy hz => mul_le_mul_of_nonneg_left (hy hz).2 hκ)
      (H.mono fun _ hy hz => mul_le_mul_of_nonneg_left (hy hz).1 hκ)
    have cast : ((i-j).natAbs:ℝ)=(i:ℝ)-j := by
      have hh : ((i-j).natAbs:ℤ)=i-j := by rw [Int.natCast_natAbs,abs_of_pos (sub_pos.mpr hij)]
      simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun z : ℤ => (z:ℝ)) hh
    rw [cast]; convert Z using 1; congr 3; ring

end KS.Stability