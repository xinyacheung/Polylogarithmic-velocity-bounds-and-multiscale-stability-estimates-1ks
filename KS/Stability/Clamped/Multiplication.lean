import KS.Stability.Clamped.GreenLinear
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

abbrev CellCoeffs := C(Icc (0:ℝ) 1,ℝ)
noncomputable def clipToInterval (y : ℝ) : Icc (0:ℝ) 1 := projIcc 0 1 zero_le_one y
noncomputable def cellProduct (q : CellCoeffs) (x : CellL2) : CellL2 := by
  let F := fun y : ℝ => q (clipToInterval y)*x y
  have H : MemLp F 2 cellMeasure := (Lp.memLp x).of_le_mul
    (((q.continuous.comp continuous_projIcc).aestronglyMeasurable).mul (Lp.aestronglyMeasurable x))
    (Eventually.of_forall (fun y => by
      change ‖q (clipToInterval y)*x y‖ ≤ ‖q‖*‖x y‖
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (q.norm_coe_le_norm _) (norm_nonneg _)))
  exact H.toLp F

theorem cell_product_ae (q : CellCoeffs) (x : CellL2) :
    cellProduct q x =ᵐ[cellMeasure] fun y => q (clipToInterval y)*x y := by
  unfold cellProduct; exact MemLp.coeFn_toLp _

theorem cell_product_bound (q : CellCoeffs) (x : CellL2) :
    ‖cellProduct q x‖ ≤ ‖q‖*‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cell_product_ae q x] with y hy
  rw [hy,norm_mul]; exact mul_le_mul_of_nonneg_right (q.norm_coe_le_norm _) (norm_nonneg _)

noncomputable def cellMultiplier (q : CellCoeffs) : CellL2 →L[ℝ] CellL2 := by
  let L : CellL2 →ₗ[ℝ] CellL2 := {
    toFun := cellProduct q
    map_add' := fun x z => by
      apply Lp.ext
      filter_upwards [cell_product_ae q (x+z),cell_product_ae q x,cell_product_ae q z,
        Lp.coeFn_add x z,Lp.coeFn_add (cellProduct q x) (cellProduct q z)] with y h h1 h2 h3 h4
      simp only [h,h3,h4,Pi.add_apply,h1,h2,mul_add]
    map_smul' := fun r x => by
      apply Lp.ext
      filter_upwards [cell_product_ae q (r • x),cell_product_ae q x,
        Lp.coeFn_smul r x,Lp.coeFn_smul r (cellProduct q x)] with y h h1 h2 h3
      change (cellProduct q (r • x)) y = (r • cellProduct q x) y
      simp only [h,h2,h3,Pi.smul_apply,smul_eq_mul,h1]; ring }
  exact L.mkContinuous ‖q‖ (cell_product_bound q)

noncomputable def cellMultiplication : CellCoeffs →L[ℝ] (CellL2 →L[ℝ] CellL2) := by
  let M : CellCoeffs →ₗ[ℝ] (CellL2 →L[ℝ] CellL2) := {
    toFun := cellMultiplier
    map_add' := fun a b => by
      ext x : 1; apply Lp.ext
      filter_upwards [cell_product_ae (a+b) x,cell_product_ae a x,cell_product_ae b x,
        Lp.coeFn_add (cellProduct a x) (cellProduct b x)] with y h h1 h2 h3
      change (cellProduct (a+b) x) y = (cellProduct a x+cellProduct b x) y
      simp only [h,h3,Pi.add_apply,h1,h2,ContinuousMap.add_apply,add_mul]
    map_smul' := fun r a => by
      ext x : 1; apply Lp.ext
      filter_upwards [cell_product_ae (r • a) x,cell_product_ae a x,Lp.coeFn_smul r (cellProduct a x)] with y h h1 h2
      change (cellProduct (r • a) x) y=(r • cellProduct a x) y
      simp only [h,h2,Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,h1,mul_assoc] }
  refine M.mkContinuous 1 (fun q => ?_)
  rw [one_mul]; exact (cellMultiplier q).opNorm_le_bound (norm_nonneg _) (cell_product_bound q)

end KS.Stability