import KS.Stability.PhysicalSpace.ActualClampedEnergySolution
import KS.Stability.Clamped.GreenLinear
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
local instance : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure]⟩

/-- Separate time and space in the actual curvature identity, without changing
either the path or its spacetime curvature. -/
theorem clamped_curvature_time_test
    (W : ClampedEvolution φ hφ s l d v e M f)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (x y : CellL2)
    (hx : (x : ℝ → ℝ) =ᵐ[cellMeasure] g)
    (hy : (y : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g)
    (a : C(TimeInterval T,ℝ)) :
    (∫ r, a (projIcc 0 T.val T.property r) * inner ℝ (W.curvature r) x
      ∂timeMeasure T) =
    ∫ r, a (projIcc 0 T.val T.property r) *
      inner ℝ (W.path (projIcc 0 T.val T.property r)) y ∂timeMeasure T := by
  let G : C(TimeInterval T,CellL2) := ⟨fun t => a t • x,a.continuous.smul continuous_const⟩
  let D : C(TimeInterval T,CellL2) := ⟨fun t => a t • y,a.continuous.smul continuous_const⟩
  have hG (t : TimeInterval T) : (G t : ℝ → ℝ) =ᵐ[cellMeasure] fun z => a t*g z := by
    filter_upwards [Lp.coeFn_smul (a t) x,hx] with z h1 h2
    change (a t • x) z=a t*g z
    rw [h1]; simp only [Pi.smul_apply,smul_eq_mul,h2]
  have hD (t : TimeInterval T) : (D t : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (fun z => a t*g z) := by
    filter_upwards [Lp.coeFn_smul (a t) y,hy] with z h1 h2
    change (a t • y) z=iteratedDeriv 2 (fun z => a t*g z) z
    rw [h1]; simp only [Pi.smul_apply,smul_eq_mul,h2,iteratedDeriv_const_mul_field]
  have H := W.curvatureIdentity (fun t z => a t*g z) G D
    (fun _ => contDiff_const.mul hg) hG hD
  rw [MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le T.property] at H
  calc
    _ = ∫ r,inner ℝ (W.curvature r) ((timeLift G) r) ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [time_lift_ae G] with r hr
      rw [hr]; simp only [G,ContinuousMap.coe_mk,real_inner_smul_right]
    _ = _ := H
    _ = _ := by simp only [D,ContinuousMap.coe_mk,real_inner_smul_right,timeMeasure]

end KS.Stability
