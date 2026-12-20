import KS.Stability.Reverse.JointLocalFreeFeetTransfer
open Set
namespace KS.Stability

/-- A terminal minimizing foot in a finite interval stays minimizing along
its incoming straight segment. A strict improvement in age gives a
unique minimizer, even when the terminal value has several feet. -/
theorem reverse_joint_local_free_ray_foot (H : ℝ → ℝ)
    {a b T t q v : ℝ} (ht : 0 < t) (hT : t ≤ T) (_hq : q ∈ Icc a b)
    (terminal : ∀ z ∈ Icc a b, shallowForesightAction H T (q+T*v) q ≤
      shallowForesightAction H T (q+T*v) z) :
    (∀ z ∈ Icc a b, shallowForesightAction H t (q+t*v) q ≤
      shallowForesightAction H t (q+t*v) z) ∧
    (t < T → ∀ z ∈ Icc a b, z ≠ q → shallowForesightAction H t (q+t*v) q <
      shallowForesightAction H t (q+t*v) z) := by
  have hp := lt_of_lt_of_le ht hT
  have idn (z : ℝ) :
      shallowForesightAction H t (q+t*v) z-shallowForesightAction H t (q+t*v) q =
      (shallowForesightAction H T (q+T*v) z-shallowForesightAction H T (q+T*v) q) +
        (z-q)^2*(T-t)/(2*t*T) := by
    unfold shallowForesightAction
    field_simp
    ring
  constructor
  · intro z hz
    have hc : 0 ≤ (z-q)^2*(T-t)/(2*t*T) := by positivity
    linarith only [idn z,terminal z hz,hc]
  · intro hlt z hz hne
    have hs : 0 < (z-q)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hc : 0 < (z-q)^2*(T-t)/(2*t*T) := by positivity
    linarith only [idn z,terminal z hz,hc]

end KS.Stability
