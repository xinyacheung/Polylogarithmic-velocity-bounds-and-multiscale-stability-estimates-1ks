import KS.Stability.Reverse.JointLocalMarkerClosedFeet
open Set Filter
open scoped Topology
namespace KS.Stability

/-- Within the finite parent rectangle a genuine velocity hull may be
enlarged by an arbitrary open interval, uniformly for all nearby feet. -/
theorem reverse_joint_local_marker_speed_room
    (H : ℝ → ℝ → ℝ) {a b h T t x m M : ℝ} (ht : t∈Icc 0 T)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b))
    (room : ∀ q∈Icc a b,(∀ z∈Icc a b,shallowForesightAction (H t) h x q≤shallowForesightAction (H t) h x z) →
      (x-q)/h∈Ioo m M) :
    ∃ ε>0,∀ u∈Icc 0 T,∀ y, |u-t|<ε → |y-x|<ε → ∀ f∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction (H u) h y f≤shallowForesightAction (H u) h y z) →
      (y-f)/h∈Ioo m M := by
  by_contra! no
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have dp (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  have dt : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))
  choose u hu y ut yx f inside best bad using fun n => no (δ n) (dp n)
  have near (Y : ℕ→ℝ) (X : ℝ) (hy : ∀ n, |Y n-X|<δ n) : Tendsto Y atTop (𝓝 X) := by
    rw [Metric.tendsto_nhds]
    intro ε ep
    filter_upwards [dt (Iio_mem_nhds ep)] with n hn
    exact (hy n).trans hn
  have evt := reverse_joint_local_marker_speed_usc H ht hc u y f hu inside
    (near u t ut) (near y x yx) best room
  obtain ⟨n,hs⟩ := evt.exists
  exact bad n hs

end KS.Stability
