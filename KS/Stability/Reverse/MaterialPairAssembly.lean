import KS.Stability.Reverse.PhysicalWeightedPair
import KS.Stability.Reverse.ActualPressureInEnergy
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_material_pair_assembly (B : C(ℝ,ℝ)) (p D Z : CellL2)
    (H : C1ZeroExtension (ancestorExp B p) D Z) (l w : ℝ) (hw : 0<w)
    (qt d F : ℝ → ℝ) (hq : MemLp qt ∞ cellMeasure)
    (hd : MemLp d ∞ cellMeasure)
    (eq : ∀ᵐ y ∂cellMeasure,qt y/2+d y=F (l+w*y)*Real.exp (2*B y)) :
    roughCellPair qt p p / 2 + roughCellPair d p p =
      ∫ x,F x*((Real.sqrt w)⁻¹*jetRep Z ((x-l)/w))^2 := by
  have P : MemLp (fun y => p y*p y) 1 cellMeasure := (Lp.memLp p).fun_mul (Lp.memLp p)
  have I := (memLp_one_iff_integrable.mp (hq.fun_mul (r := 1) P)).const_mul (2:ℝ)⁻¹
  have J := memLp_one_iff_integrable.mp (hd.fun_mul (r := 1) P)
  rw [reverse_physical_weighted_pair B p D Z H l w hw F]
  unfold roughCellPair
  rw [div_eq_inv_mul,←integral_const_mul,←integral_add I J]
  apply integral_congr_ae
  filter_upwards [eq] with y eqy
  change (2:ℝ)⁻¹*(qt y*(p y*p y))+d y*(p y*p y)=(F (l+w*y)*Real.exp (2*B y))*(p y*p y)
  rw [←eqy]
  ring
end KS.Stability
