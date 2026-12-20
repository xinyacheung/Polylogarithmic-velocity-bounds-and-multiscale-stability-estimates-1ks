import KS.Stability.Reverse.JointLocalMarkerMesh
import KS.Stability.Reverse.JointLocalMarkerAscoli
import KS.Stability.Reverse.JointLocalMarkerLimitSlope
import KS.Stability.Reverse.JointLocalMarkerExtrema
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- Existence of an actual protected fixed-base marker, not merely a
prescribed path satisfying an inclusion. Along the absolutely continuous
limit its velocity is the convex combination of two genuine finite feet. -/
theorem reverse_joint_local_actual_marker_exists (H : ℝ → ℝ → ℝ)
    {a b h T g M : ℝ} (ab : a≤b) (hp : 0<h) (tp : 0<T) (mp : 0≤M)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b))
    (cap : ∀ t∈Icc 0 T,∀ x, |x-g|≤M*T → ∀ f∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction (H t) h x f≤shallowForesightAction (H t) h x z) →
      |(x-f)/h|≤M) :
    ∃ Z : ℝ→ℝ, Z 0=g ∧ AbsolutelyContinuousOnInterval Z 0 T ∧
      (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Z t-Z u|≤M*|t-u|) ∧
      ∀ᵐ t : ℝ, t∈Icc 0 T → ∃ l∈Icc a b, ∃ u∈Icc a b, ∃ θ∈Icc (0:ℝ) 1,
      (∀ z∈Icc a b,shallowForesightAction (H t) h (Z t) l≤shallowForesightAction (H t) h (Z t) z) ∧
      (∀ z∈Icc a b,shallowForesightAction (H t) h (Z t) u≤shallowForesightAction (H t) h (Z t) z) ∧
      deriv Z t=θ*((Z t-l)/h)+(1-θ)*((Z t-u)/h) := by
  have slice (t : ℝ) (ht : t∈Icc 0 T) : ContinuousOn (H t) (Icc a b) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)
  let N := fun n : ℕ => n+1
  let τ := fun n : ℕ => T/(N n:ℝ)
  have np (n : ℕ) : 0<N n := Nat.succ_pos _
  have nr (n : ℕ) : 0<(N n:ℝ) := by exact_mod_cast np n
  have step (n : ℕ) : 0<τ n := div_pos tp (nr n)
  have endt (n : ℕ) : (N n:ℝ)*τ n=T := by dsimp only [τ]; field_simp [(nr n).ne']
  have small : Tendsto τ atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul T
    simpa [τ,N,div_eq_mul_inv] using H
  choose Y v f init lip feet chords using fun n => reverse_joint_local_marker_mesh H ab hp tp mp slice cap (N n) (np n)
  obtain ⟨Z,k,km,start,Zlip,point⟩ := reverse_joint_local_marker_ascoli Y tp.le mp init lip
  have lz : LipschitzOnWith ⟨M,mp⟩ Z (Icc 0 T) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => Zlip x hx y hy
  have ac : AbsolutelyContinuousOnInterval Z 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le tp.le]; exact lz
  refine ⟨Z,start,ac,Zlip,?_⟩
  filter_upwards [ac.ae_differentiableAt,Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume T] with t hd nz nt
  intro ht
  have it : t∈Ioo 0 T := ⟨lt_of_le_of_ne ht.1 (Ne.symm nz),lt_of_le_of_ne ht.2 nt⟩
  have df := hd (by rwa [uIcc_of_le tp.le])
  obtain ⟨l,hl,u,hu,lm,um,range⟩ := reverse_joint_local_marker_extrema (H t) (h:=h) (x:=Z t) ab (slice t ht)
  let lo := (Z t-l)/h
  let hi := (Z t-u)/h
  have estimate (A B : ℝ) (lower : A<lo) (upper : hi<B) : deriv Z t∈Icc A B := by
    apply reverse_joint_local_marker_limit_slope H Z (Y∘k) (v∘k) (f∘k) (N∘k) (τ∘k) mp it hc
      (fun n => step (k n)) (small.comp km.tendsto_atTop) (fun n => endt (k n)) point
      (fun n => lip (k n)) (fun n => feet (k n)) (fun n => chords (k n)) df
    intro q hq qm
    exact ⟨lower.trans_le (range q hq qm).1,(range q hq qm).2.trans_lt upper⟩
  have actual : deriv Z t∈Icc lo hi := by
    constructor
    · by_contra! h
      have E := (estimate ((deriv Z t+lo)/2) (hi+1) (by linarith) (by linarith)).1
      linarith
    · by_contra! h
      have E := (estimate (lo-1) ((deriv Z t+hi)/2) (by linarith) (by linarith)).2
      linarith
  obtain ⟨θ,hθ,eq⟩ := reverse_joint_marker_speed_blend actual
  exact ⟨l,hl,u,hu,θ,hθ,lm,um,eq⟩

end KS.Stability


