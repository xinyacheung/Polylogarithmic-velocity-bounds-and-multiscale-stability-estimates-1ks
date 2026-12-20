import KS.Stability.Reverse.JointLocalMarkerSpeedCap
open Set
namespace KS.Stability

/-- A longer-age minimizing foot gives a genuine shorter-age support at
the very same site with the same slope. Every competitor stays inside the
original birth interval. -/
theorem reverse_joint_local_short_support (H : ℝ→ℝ)
    {a b h T X f : ℝ} (hp : 0<h) (hT : h≤T)
    (best : ∀ z∈Icc a b,shallowForesightAction H T X f≤shallowForesightAction H T X z) :
    ∀ z∈Icc a b, H f+((X-f)/T)*(z-f)-(z-f)^2/(2*h)≤H z := by
  intro z hz
  have tp := hp.trans_le hT
  have sq := div_le_div_of_nonneg_left (sq_nonneg (z-f)) (by positivity : 0<2*h)
    (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ)≤2))
  have eq : shallowForesightAction H T X z-shallowForesightAction H T X f =
      H z-(H f+((X-f)/T)*(z-f)-(z-f)^2/(2*T)) := by
    unfold shallowForesightAction; field_simp; ring
  linarith only [best z hz,eq,sq]

end KS.Stability
