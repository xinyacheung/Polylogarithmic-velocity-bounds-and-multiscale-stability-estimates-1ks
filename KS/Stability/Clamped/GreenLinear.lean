import KS.Stability.Clamped.GreenInverse
import KS.Stability.Clamped.SmoothDense
import KS.Stability.Clamped.AdjointCurve
import Mathlib.Analysis.Normed.Operator.Extend
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology BoundedContinuousFunction
namespace KS.Stability
local instance : IsFiniteMeasure cellMeasure := ⟨by simp [cellMeasure]⟩

noncomputable def cellRestrict : C(ℝ,ℝ) →ₗ[ℝ] CellL2 := by
  let I := Icc (0:ℝ) 1
  let θ : C(ℝ,I) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩
  let B := ContinuousMap.linearIsometryBoundedOfCompact I ℝ ℝ
  let C := BoundedContinuousFunction.compContinuousCLM ℝ ℝ θ
  let L := BoundedContinuousFunction.toLp (E := ℝ) 2 cellMeasure ℝ
  let R : C(ℝ,ℝ) →ₗ[ℝ] C(I,ℝ) := {
    toFun := fun f => ⟨fun y => f y.val,f.continuous.comp continuous_subtype_val⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact L.toLinearMap.comp (C.toLinearMap.comp (B.toLinearMap.comp R))

theorem cell_restrict_ae (g : C(ℝ,ℝ)) : cellRestrict g =ᵐ[cellMeasure] g := by
  unfold cellRestrict
  dsimp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  apply (BoundedContinuousFunction.coeFn_toLp 2 cellMeasure ℝ _).trans
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with y hy
  change g (projIcc 0 1 zero_le_one y).val=g y
  rw [projIcc_of_mem zero_le_one ⟨hy.1.le,hy.2⟩]

theorem cell_restrict_dense : DenseRange cellRestrict := by
  apply clamped_smooth_dense.mono
  rintro x ⟨g,hg,_,_,_,_,he⟩
  exact ⟨⟨g,hg.continuous⟩,Lp.ext ((cell_restrict_ae ⟨g,hg.continuous⟩).trans he)⟩

noncomputable def primitiveC : C(ℝ,ℝ) →ₗ[ℝ] C(ℝ,ℝ) where
  toFun f := ⟨cellPrimitive f,continuous_iff_continuousAt.mpr (fun x => (cell_primitive_deriv f.continuous x).continuousAt)⟩
  map_add' f g := by
    ext x; exact intervalIntegral.integral_add (f.continuous.intervalIntegrable ..) (g.continuous.intervalIntegrable ..)
  map_smul' a f := by ext x; exact intervalIntegral.integral_const_mul a f

noncomputable def greenC : C(ℝ,ℝ) →ₗ[ℝ] C(ℝ,ℝ) := by
  let p := primitiveC
  let C := p.comp (p.comp p)
  let D := p.comp C
  let ev : C(ℝ,ℝ) →ₗ[ℝ] ℝ := { toFun := fun f => f 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let a := ev.comp C - (3:ℝ) • ev.comp D
  let b := (2:ℝ) • ev.comp D - ev.comp C
  let g₂ : C(ℝ,ℝ) := ⟨fun y => y^2,continuous_id.pow 2⟩
  let g₃ : C(ℝ,ℝ) := ⟨fun y => y^3,continuous_id.pow 3⟩
  exact D + a.smulRight g₂ + b.smulRight g₃

theorem greenC_apply (f : C(ℝ,ℝ)) (x : ℝ) : greenC f x=cellGreen f x := rfl

end KS.Stability