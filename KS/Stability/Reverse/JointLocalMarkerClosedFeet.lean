import KS.Stability.Reverse.JointLocalMarkerEuler
open Set Filter
open scoped Topology
namespace KS.Stability

/-- Genuine finite minimizing feet have closed graph as the clock and
receiver move together. All height continuity is on the physical compact
birth rectangle. -/
theorem reverse_joint_local_marker_closed_feet
    (H : ℝ → ℝ → ℝ) {a b h T t x : ℝ} (ht : t∈Icc 0 T)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b))
    (τ X f : ℕ→ℝ) (times : ∀ n, τ n∈Icc 0 T) (feet : ∀ n, f n∈Icc a b)
    (tc : Tendsto τ atTop (𝓝 t)) (xc : Tendsto X atTop (𝓝 x))
    (best : ∀ n,∀ z∈Icc a b,shallowForesightAction (H (τ n)) h (X n) (f n)≤
      shallowForesightAction (H (τ n)) h (X n) z) :
    ∃ q∈Icc a b,∃ k : ℕ→ℕ, StrictMono k ∧ Tendsto (f ∘ k) atTop (𝓝 q) ∧
      ∀ z∈Icc a b,shallowForesightAction (H t) h x q≤shallowForesightAction (H t) h x z := by
  obtain ⟨q,hq,k,km,fc⟩ := isCompact_Icc.tendsto_subseq feet
  refine ⟨q,hq,k,km,fc,?_⟩
  have tc' := tc.comp km.tendsto_atTop
  have xc' := xc.comp km.tendsto_atTop
  have vals (u : ℕ→ℝ) (v : ℝ) (uv : Tendsto u atTop (𝓝 v)) (im : ∀ n,u n∈Icc a b) (iv : v∈Icc a b) :
      Tendsto (fun n => shallowForesightAction (H (τ (k n))) h (X (k n)) (u n)) atTop
        (𝓝 (shallowForesightAction (H t) h x v)) := by
    have Hc := (hc (t,v) ⟨ht,iv⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tc'.prodMk_nhds uv,Eventually.of_forall (fun n => ⟨times (k n),im n⟩)⟩)
    exact Hc.add (((xc'.sub uv).pow 2).div_const _)
  intro z hz
  exact le_of_tendsto_of_tendsto' (vals _ q fc (fun n => feet (k n)) hq)
    (vals (fun _ => z) z tendsto_const_nhds (fun _ => hz) hz) (fun n => best (k n) z hz)

/-- Near an actual point, every sequence of selected polygonal speeds
eventually lies in any open interval containing all actual minimizing
foot velocities there. No continuity of a selected minimizing foot is needed. -/
theorem reverse_joint_local_marker_speed_usc
    (H : ℝ → ℝ → ℝ) {a b h T t x m M : ℝ} (ht : t∈Icc 0 T)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b))
    (τ X f : ℕ→ℝ) (times : ∀ n, τ n∈Icc 0 T) (feet : ∀ n, f n∈Icc a b)
    (tc : Tendsto τ atTop (𝓝 t)) (xc : Tendsto X atTop (𝓝 x))
    (best : ∀ n,∀ z∈Icc a b,shallowForesightAction (H (τ n)) h (X n) (f n)≤
      shallowForesightAction (H (τ n)) h (X n) z)
    (room : ∀ q∈Icc a b,(∀ z∈Icc a b,shallowForesightAction (H t) h x q≤shallowForesightAction (H t) h x z) →
      (x-q)/h∈Ioo m M) :
    ∀ᶠ n in atTop,(X n-f n)/h∈Ioo m M := by
  by_contra no
  obtain ⟨k,km,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  obtain ⟨q,hq,j,jm,fc,hit⟩ := reverse_joint_local_marker_closed_feet H ht hc (τ∘k) (X∘k) (f∘k)
    (fun n => times (k n)) (fun n => feet (k n)) (tc.comp km.tendsto_atTop) (xc.comp km.tendsto_atTop)
    (fun n z hz => best (k n) z hz)
  have conv := (((xc.comp km.tendsto_atTop).comp jm.tendsto_atTop).sub fc).div_const h
  have near : ∀ᶠ n : ℕ in atTop,(X (k (j n))-f (k (j n)))/h∈Ioo m M := conv (isOpen_Ioo.mem_nhds (room q hq hit))
  obtain ⟨n,hn⟩ := near.exists
  exact bad (j n) hn

end KS.Stability

