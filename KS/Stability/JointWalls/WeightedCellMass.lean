import KS.Stability.Clamped.ReverseAncestorSpatial
import KS.Stability.Estimates.WeakTestDensityLimit
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_weighted_cell_mass (B : C(ℝ,ℝ)) (q : ℝ → ℝ)
    (same : ∀ y∈Icc (0:ℝ) 1,q y=Real.exp (2*B y)) (p : CellL2) :
    ‖ancestorExp B p‖^2=roughCellPair q p p := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae (μ:=cellMeasure)
  filter_upwards [cell_mulC_ae (ancestorExpC B) p,
    ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx h
  change (ancestorExp B p) x=Real.exp (B x)*p x at hx
  change inner ℝ ((ancestorExp B p) x) ((ancestorExp B p) x)=q x*(p x*p x)
  rw [hx,same x (mem_Icc_of_Ioc h),Real.inner_apply,two_mul,Real.exp_add]
  ring
end KS.Stability