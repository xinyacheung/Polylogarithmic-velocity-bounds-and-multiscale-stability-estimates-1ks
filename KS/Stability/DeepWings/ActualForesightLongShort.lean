import KS.Stability.DeepWings.ActualForesightConcave
import KS.Stability.DeepWings.ActualForesightOrder
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Select the optimal physical secant width using the true discrepancy
of the short-age and long-age values. The one-sided slope error scales
as the square root of the height discrepancy divided by the short age. -/
theorem actual_deep_wing_true_long_short_order {H H₀ : ℝ → ℝ} {a b h L E x y v w : ℝ}
    (cap : a≤b) (hp : 0<h) (Lp : 0<L) (Ep : 0<E) (xy : x<y)
    (hc : ContinuousOn H (Icc a b)) (hc₀ : ContinuousOn H₀ (Icc a b))
    (hv : v∈Icc a b) (hw : w∈Icc a b)
    (ha : ∀ z∈Icc a b,shallowForesightAction H h x v≤shallowForesightAction H h x z)
    (hb : ∀ z∈Icc a b,shallowForesightAction H h y w≤shallowForesightAction H h y z)
    (close : ∀ z,|finiteProtectedHLValue H a b h z-finiteProtectedHLValue H₀ a b L z|≤E) :
    (y-w)/h-(x-v)/h≤(y-x)/L+6*Real.sqrt (E/h) := by
  let F := finiteProtectedHLValue H a b h
  let G := finiteProtectedHLValue H₀ a b L
  let r := Real.sqrt (E*h)
  have rp : 0<r := Real.sqrt_pos.2 (mul_pos Ep hp)
  have r2 : r^2=E*h := Real.sq_sqrt (mul_nonneg Ep.le hp.le)
  have d : r/h=Real.sqrt (E/h) := by
    have H : (r/h)^2=E/h := by rw [div_pow,r2]; field_simp [hp.ne']
    have B := Real.sq_sqrt (div_nonneg Ep.le hp.le)
    exact (sq_eq_sq₀ (div_nonneg rp.le hp.le) (Real.sqrt_nonneg _)).mp (H.trans B.symm)
  have scale : 4*E/r+2*r/h=6*Real.sqrt (E/h) := by
    rw [←d]
    field_simp [rp.ne',hp.ne']
    nlinarith only [r2]
  have supportL := actual_deep_wing_finite_foresight_support hp hc hv ha
  have supportR := actual_deep_wing_finite_foresight_support hp hc hw hb
  have lower := actual_deep_wing_finite_foresight_concave cap Lp hc₀
  have C := actual_deep_wing_foresight_order F G hp Lp Ep.le rp xy lower close supportL supportR
  exact C.trans_eq (by rw [add_assoc,scale])

end KS.Stability
