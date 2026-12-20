import KS.Stability.DeepWings.ActualForesightOrder
open Set
namespace KS.Stability

/-- At each actual finite Hopf–Lax slice every pair of selected feet has
the same one-sided slope control. This yields the spatial one-sided
Lipschitz bound needed for sticking; no foot ordering is imposed. -/
theorem actual_deep_wing_foresight_foot_order {H : ℝ → ℝ}
    {a b h x y v w : ℝ} (hp : 0<h) (xy : x<y)
    (hc : ContinuousOn H (Icc a b))
    (hv : v∈Icc a b) (hw : w∈Icc a b)
    (ha : ∀ z∈Icc a b,shallowForesightAction H h x v≤shallowForesightAction H h x z)
    (hb : ∀ z∈Icc a b,shallowForesightAction H h y w≤shallowForesightAction H h y z) :
    (y-w)/h-(x-v)/h≤(y-x)/h := by
  let F := finiteProtectedHLValue H a b h
  have P : F y≤F x+(x-v)/h*(y-x)+(y-x)^2/(2*h) :=
    actual_deep_wing_finite_foresight_support hp hc hv ha y
  have Q : F x≤F y+(y-w)/h*(x-y)+(x-y)^2/(2*h) :=
    actual_deep_wing_finite_foresight_support hp hc hw hb x
  have R : ((y-w)/h-(x-v)/h)*(y-x)≤((y-x)/h)*(y-x) := by
    linarith only [P,Q,show (y-x)^2/(2*h)+(x-y)^2/(2*h)=((y-x)/h)*(y-x) by ring]
  exact le_of_mul_le_mul_right R (sub_pos.mpr xy)

end KS.Stability
