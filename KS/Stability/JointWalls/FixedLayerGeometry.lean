import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- At every time shared by two time windows the exact two rays are the
same. The spatial rectangle, height and observation age are held fixed. -/
theorem joint_wall_fixed_layer_geometry (H : ℝ → ℝ → ℝ) {a b s t u v : ℝ}
    (ab : a≤b) (st : s≤t) (uv : u≤v) (h τ x : ℝ) (old : τ∈Icc a b) (new : τ∈Icc s t) :
    finiteClippedEnvelopeGeometry H ab uv h (τ,x)=finiteClippedEnvelopeGeometry H st uv h (τ,x) := by
  let F := finiteClippedEnvelopeGap H ab uv h
  let G := finiteClippedEnvelopeGap H st uv h
  have slice (y : ℝ) : F (τ,y)=G (τ,y) := by
    simp only [F,G,finiteClippedEnvelopeGap,projIcc_of_mem ab old,projIcc_of_mem st new]
  have ray (d : ℝ) : gapRayLength F d (τ,x)=gapRayLength G d (τ,x) := by
    unfold gapRayLength gapRayRadii positiveGapRay
    simp only [slice]
  change gapRayLength F (-1) (τ,x)*gapRayLength F 1 (τ,x)/(2*h^2)=_
  rw [ray,ray]; rfl
end KS.Stability
