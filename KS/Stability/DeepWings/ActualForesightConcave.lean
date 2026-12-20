import KS.Stability.FiniteIntervals.ProtectedHLMinimum
import Mathlib.Analysis.Convex.Function
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The actual long-age finite birth value loses precisely its
quadratic curvature after subtracting the receiving parabola.
Minimizing at the barycentre uses one true foot in the original box. -/
theorem actual_deep_wing_finite_foresight_concave {H : ℝ → ℝ} {a b h : ℝ}
    (cap : a≤b) (hp : 0<h) (ct : ContinuousOn H (Icc a b)) :
    ConcaveOn ℝ univ (fun x => finiteProtectedHLValue H a b h x-x^2/(2*h)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ θ η θp ηp add
  let z := θ*x+η*y
  have HC (r : ℝ) : ContinuousOn (shallowForesightAction H h r) (Icc a b) :=
    ct.add (((continuous_const.sub continuous_id).pow 2).div_const _).continuousOn
  obtain ⟨v,hv,best⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr cap) (HC z)
  have ex (r : ℝ) : finiteProtectedHLValue H a b h r≤shallowForesightAction H h r v :=
    csInf_le ((isCompact_Icc.image_of_continuousOn (HC r)).bddBelow) ⟨v,hv,rfl⟩
  have eq := finiteProtectedHLValue_eq_of_min hv (fun w hw => best hw)
  change θ*(finiteProtectedHLValue H a b h x-x^2/(2*h))+
    η*(finiteProtectedHLValue H a b h y-y^2/(2*h))≤finiteProtectedHLValue H a b h z-z^2/(2*h)
  rw [eq]
  calc
    _ ≤ θ*(shallowForesightAction H h x v-x^2/(2*h))+
        η*(shallowForesightAction H h y v-y^2/(2*h)) := add_le_add
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (ex x) _) θp)
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (ex y) _) ηp)
    _ = _ := by
      unfold shallowForesightAction
      dsimp only [z]
      field_simp [hp.ne']
      linear_combination ((2*h)*H v+v^2)*(add)

end KS.Stability
