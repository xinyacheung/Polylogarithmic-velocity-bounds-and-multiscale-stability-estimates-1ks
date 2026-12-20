import KS.Stability.Estimates.NestedActualWallShell
import KS.Stability.JointWalls.WallProfileTimeDerivative
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- A cutoff moving in a physical tube, observed in a possibly dilating
child cell. The two derivatives below refer to different coordinates. -/
noncomputable def physicalTubeCut (ψ : ℝ → ℝ) (l d v e o u w t y : ℝ) : ℝ :=
  ψ ((l+v*t+(d+e*t)*y-(o+u*t))/w)
theorem physical_tube_cut_material (ψ ψ' : ℝ → ℝ) (hψ : ∀ z,HasDerivAt ψ (ψ' z) z)
    (l d v e o u w t y U : ℝ) (hd : 0<d+e*t) :
    let ξ := (l+v*t+(d+e*t)*y-(o+u*t))/w
    let q := physicalTubeCut ψ l d v e o u w
    let qy := ψ' ξ*((d+e*t)/w)
    let qt := ψ' ξ*((v+e*y-u)/w)
    HasDerivAt (q t) qy y ∧ HasDerivAt (fun r => q r y) qt t ∧
      (U-v-e*y)/(d+e*t)*qy+qt=(U-u)/w*ψ' ξ := by
  intro ξ q qy qt
  have space := (((((hasDerivAt_id y).const_mul (d+e*t)).const_add (l+v*t)).sub_const (o+u*t)).div_const w)
  have time := (((((hasDerivAt_id t).const_mul v).const_add l).add
    ((((hasDerivAt_id t).const_mul e).const_add d).mul_const y)).sub (((hasDerivAt_id t).const_mul u).const_add o)).div_const w
  refine ⟨?_,?_,?_⟩
  · convert (hψ ξ).comp y space using 1 <;> simp [q,qy,Function.comp_def]; rfl
  · convert (hψ ξ).comp t time using 1 <;> simp [q,qt,physicalTubeCut,Function.comp_def]
  · dsimp [qy,qt]
    field_simp [hd.ne']
    ring
end KS.Stability
