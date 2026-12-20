import KS.Stability.JointWalls.LocalActiveWidth
import KS.Stability.FiniteIntervals.AffineWallCover
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Each real child interval inherits finite affine walls and convex tube
geometry after restriction to one of its complete descendant windows. -/
theorem joint_wall_restricted_child_geometry (L D : ℝ → ℝ) {a b s t : ℝ}
    (as₀ : a≤s) (st : s≤t) (tb : t≤b)
    (cover : WallCover L (fun x=>L x+D x) a b)
    (hull : Convex ℝ (jointWallInteriorOn a b L (fun x=>L x+D x)))
    (wide : ∀ x∈Icc a b,0<D x) :
    WallCover L (fun x=>L x+D x) s t ∧ Convex ℝ (jointWallInteriorOn s t L (fun x=>L x+D x)) ∧
    ∀ x∈Icc s t,0<D x := by
  have sub : Icc s t⊆Icc a b:=Icc_subset_Icc as₀ tb
  refine ⟨cover.onInterval as₀ st tb,?_,fun x hx=>wide x (sub hx)⟩
  have same : jointWallInteriorOn s t L (fun x=>L x+D x)=
      {z : ℝ×ℝ | z.1∈Icc s t}∩jointWallInteriorOn a b L (fun x=>L x+D x):=by
    ext z
    exact ⟨fun hz=>⟨hz.1,sub hz.1,hz.2⟩,fun hz=>⟨hz.1,hz.2.2⟩⟩
  rw [same]
  exact (joint_wall_time_strip s t).inter hull
end KS.Stability