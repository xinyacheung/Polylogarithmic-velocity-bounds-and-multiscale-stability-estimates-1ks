import KS.Stability.Estimates.NestedChildPullback
import KS.Stability.JointWalls.WallTransferContinuity
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem shell_multiplier_cap (x : C(ℝ,ℝ)) (K : ℝ) (hK : 0≤K)
    (hx : ∀ z ∈ Icc (0:ℝ) 1, |x z|≤K) (p : CellL2) : ‖cellMulC x p‖≤K*‖p‖ := by
  let c : CellCoeffs := ⟨fun z => x z.val,x.continuous.comp continuous_subtype_val⟩
  have HC : ‖c‖≤K := (ContinuousMap.norm_le c hK).mpr fun z => hx z.val z.property
  exact (cell_product_bound c p).trans (mul_le_mul_of_nonneg_right HC (norm_nonneg _))

/-- The receiving exponential belongs exclusively to the mother chart. The
half-density of the actual reverse transfer is already in its contraction. -/
theorem mother_shell_weight (D : NestedWallFamily T) (t : TimeInterval T)
    (x L : C(ℝ,ℝ)) (K d : ℝ) (hK : 0≤K) (hx : ∀ y ∈ Icc (0:ℝ) 1, |x y|≤K)
    (hs : ∀ y ∈ Icc (0:ℝ) 1,x y≠0 → d≤L ((D.childLeft t+D.childWidth t*y-D.motherLeft t)/D.motherWidth t))
    (p : CellL2) :
    let w : C(ℝ,ℝ) := ⟨fun y => Real.exp (L y),Real.continuous_exp.comp L.continuous⟩
    ‖cellMulC x (D.reverse t p)‖ ≤ (K*Real.exp (-d))*‖cellMulC w p‖ := by
  intro w
  let ℓ := wallPullbackCoeff (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) L
  let a : C(ℝ,ℝ) := ⟨fun z => x z*Real.exp (-ℓ z),x.continuous.mul (Real.continuous_exp.comp ℓ.continuous.neg)⟩
  let u := wallPullbackCoeff (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) w
  have HP : D.reverse t (cellMulC w p)=cellMulC u (D.reverse t p) :=
    nested_pullback_multiplier _ _ _ _ (D.child_pos t) (D.mother_pos t) (D.nested t) w p
  have he : cellMulC x (D.reverse t p)=cellMulC a (D.reverse t (cellMulC w p)) := by
    rw [HP]
    apply Lp.ext
    filter_upwards [cell_mulC_ae x (D.reverse t p),cell_mulC_ae a (cellMulC u (D.reverse t p)),
      cell_mulC_ae u (D.reverse t p)] with y h1 h2 h3
    rw [h1,h2,h3]
    change x y*_= (x y*Real.exp (-ℓ y))*(Real.exp (ℓ y)*_)
    rw [mul_assoc,← mul_assoc (Real.exp (-ℓ y)),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have hcap (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : |a y|≤K*Real.exp (-d) := by
    change |x y*Real.exp (-ℓ y)|≤_
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    by_cases h : x y=0
    · simp [h,mul_nonneg hK (Real.exp_pos _).le]
    exact mul_le_mul (hx y hy) (Real.exp_le_exp.mpr (neg_le_neg (hs y hy h))) (Real.exp_pos _).le hK
  rw [he]
  have k := mul_nonneg hK (Real.exp_pos (-d)).le
  exact (shell_multiplier_cap a _ k hcap _).trans (mul_le_mul_of_nonneg_left (D.reverse_bound t _) k)
end KS.Stability