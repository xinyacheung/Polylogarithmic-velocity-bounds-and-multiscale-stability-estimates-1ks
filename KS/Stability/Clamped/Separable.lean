import KS.Mathlib.SecondCountable
import KS.Stability.Clamped.GreenLinear
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace KS.Stability
local instance : IsFiniteMeasure cellMeasure := ⟨by simp [cellMeasure]⟩
theorem cell_second_countable : SecondCountableTopology CellL2 := by
  let I := Icc (0:ℝ) 1
  let θ : C(ℝ,I) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩
  let B := ContinuousMap.linearIsometryBoundedOfCompact I ℝ ℝ
  let C := BoundedContinuousFunction.compContinuousCLM ℝ ℝ θ
  let L := BoundedContinuousFunction.toLp (E := ℝ) 2 cellMeasure ℝ
  let F := fun g : C(I,ℝ) => L (C (B g))
  have hF : Continuous F := L.continuous.comp (C.continuous.comp B.continuous)
  have hD : DenseRange F := cell_restrict_dense.mono (by
    rintro z ⟨g,rfl⟩; exact ⟨⟨fun y => g y.val,g.continuous.comp continuous_subtype_val⟩,rfl⟩)
  let : TopologicalSpace.SeparableSpace CellL2 := hD.separableSpace hF
  exact UniformSpace.secondCountable_of_separable _

end KS.Stability
