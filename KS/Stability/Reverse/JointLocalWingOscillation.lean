import KS.Stability.Reverse.JointLocalIsolatedDrop
import KS.Stability.Reverse.JointReceiverForesightOrder
open Set
namespace KS.Stability

/-- All true short-foot velocities in an isolated receiver wing have
uniform oscillation, including the two different feet of the same chord. -/
theorem reverse_joint_local_wing_oscillation (H K : ℝ → ℝ)
    {l u a b h t δ E lo hi o s L R B : ℝ} (ab : a≤b) (hp : 0<h)
    (tp : 0<t) (dp : 0<δ) (sp : 0<s) (Ep : 0≤E) (_Bp : 0≤B)
    (hc : ContinuousOn H (Icc l u)) (kc : ContinuousOn K (Icc a b))
    (marker : ℤ → ℝ) :
    let T := h+t
    let F := finiteProtectedHLValue H l u h
    let G := finiteProtectedHLValue K a b T
    let fee := max (s/t+2*(2*E/δ+δ/(2*h)+δ/(2*T))) ((hi-lo)/T+4*E/δ+2*δ/h)
    (∀ z∈Icc (lo-δ) (hi+δ), |F z-G z|≤E) →
    (∀ X∈Icc (lo-δ) (hi+δ),∀ q∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction K T X q≤shallowForesightAction K T X z) →
      let A := X-t*((X-q)/T)
      A∈Icc L R ∧ ∀ j : ℤ, o+j*s∈Icc L R →
        (A<o+j*s → X-B≤marker j) ∧ (o+j*s<A → marker j≤X+B)) →
    (∀ j : ℤ, o+j*s∈Icc L R → marker j∉Icc (lo-δ-B) (hi+δ+B)) →
    ∀ x∈Icc lo hi,∀ y∈Icc lo hi,∀ v∈Icc l u,∀ w∈Icc l u,
    (∀ z∈Icc l u,shallowForesightAction H h x v≤shallowForesightAction H h x z) →
    (∀ z∈Icc l u,shallowForesightAction H h y w≤shallowForesightAction H h y z) →
      |(x-v)/h-(y-w)/h|≤fee := by
  intro T F G fee close rays iso
  have fall (x y v w : ℝ) (hx : x∈Icc lo hi) (hy : y∈Icc lo hi) (xy : x≤y)
      (hv : v∈Icc l u) (hw : w∈Icc l u)
      (vm : ∀ z∈Icc l u,shallowForesightAction H h x v≤shallowForesightAction H h x z)
      (wm : ∀ z∈Icc l u,shallowForesightAction H h y w≤shallowForesightAction H h y z) :
      (x-v)/h-(y-w)/h ≤ fee := by
    have sub : Icc (x-δ) (y+δ)⊆Icc (lo-δ) (hi+δ) :=
      Icc_subset_Icc (sub_le_sub_right hx.1 _) (add_le_add_left hy.2 _)
    apply le_trans _ (le_max_left ..)
    apply reverse_joint_local_isolated_drop H K ab hp tp dp sp xy hc kc hv hw vm wm marker
      (fun z hz => close z (sub hz))
    · intro X hX; apply rays X; apply sub
      rcases hX with (rfl|hX)
      · exact ⟨le_rfl,by linarith⟩
      · rcases hX with ⟨⟩; exact ⟨by linarith,le_rfl⟩
    · intro j hj hm
      exact iso j hj ⟨by linarith [hx.1,hm.1],by linarith [hy.2,hm.2]⟩
  have rise (x y v w : ℝ) (hx : x∈Icc lo hi) (hy : y∈Icc lo hi) (xy : x<y)
      (hv : v∈Icc l u) (hw : w∈Icc l u)
      (vm : ∀ z∈Icc l u,shallowForesightAction H h x v≤shallowForesightAction H h x z)
      (wm : ∀ z∈Icc l u,shallowForesightAction H h y w≤shallowForesightAction H h y z) :
      (y-w)/h-(x-v)/h ≤ fee := by
    have Tp := add_pos hp tp
    have Gc := actual_deep_wing_finite_foresight_concave ab Tp kc
    have ord := reverse_joint_receiver_foresight_order F G hp Tp Ep dp xy
      (Gc.subset (subset_univ _) (convex_Icc _ _))
      (fun z hz => close z ⟨by linarith [hx.1,hz.1],by linarith [hy.2,hz.2]⟩)
      (actual_deep_wing_finite_foresight_support hp hc hv vm)
      (actual_deep_wing_finite_foresight_support hp hc hw wm)
    apply le_trans _ (le_max_right ..)
    exact ord.trans (add_le_add_left (add_le_add_left
      (div_le_div_of_nonneg_right (sub_le_sub hy.2 hx.1) Tp.le) _) _)
  intro x hx y hy v hv w hw vm wm
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · exact abs_le.mpr ⟨by linarith only [rise x y v w hx hy hxy hv hw vm wm],
      fall x y v w hx hy hxy.le hv hw vm wm⟩
  · exact abs_le.mpr ⟨by linarith only [fall x x w v hx hx le_rfl hw hv wm vm],
      fall x x v w hx hx le_rfl hv hw vm wm⟩
  · exact abs_le.mpr ⟨by linarith only [fall y x w v hy hx hyx.le hw hv wm vm],
      rise y x w v hy hx hyx hw hv wm vm⟩

end KS.Stability

