import KS.Stability.Estimates.AffineWallIntersection
open Set
namespace KS.Stability
/-- A finite binary subdivision of an actual time slab with affine walls on each leaf. -/
inductive WallCover (L R : ℝ → ℝ) : ℝ → ℝ → Prop
  | leaf {a b} (ha : a ≤ b) (p v q e : ℝ)
      (left : ∀ t ∈ Icc a b,L t=p+v*t) (right : ∀ t ∈ Icc a b,R t=q+e*t) : WallCover L R a b
  | join {a b c} : WallCover L R a c → WallCover L R c b → WallCover L R a b

private theorem crossing_split (a b p v q e : ℝ) (hab : a ≤ b) :
    ∃ c ∈ Icc a b,
      ((∀ t ∈ Icc a c,p+v*t ≤ q+e*t) ∨ (∀ t ∈ Icc a c,q+e*t ≤ p+v*t)) ∧
      ((∀ t ∈ Icc c b,p+v*t ≤ q+e*t) ∨ (∀ t ∈ Icc c b,q+e*t ≤ p+v*t)) := by
  by_cases h : v=e
  · subst e
    obtain hp | hp := le_total p q
    · exact ⟨a,⟨le_rfl,hab⟩,Or.inl (fun _ _ => by linarith),Or.inl (fun _ _ => by linarith)⟩
    · exact ⟨a,⟨le_rfl,hab⟩,Or.inr (fun _ _ => by linarith),Or.inr (fun _ _ => by linarith)⟩
  let z := (q-p)/(v-e)
  have hz : z*(v-e)=q-p := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  let c := max a (min b z)
  have hc : c ∈ Icc a b := ⟨le_max_left ..,max_le hab (min_le_left ..)⟩
  have cmp (i j : ℝ) (hi : j ≤ z ∨ z ≤ i) :
      (∀ t ∈ Icc i j,p+v*t ≤ q+e*t) ∨ (∀ t ∈ Icc i j,q+e*t ≤ p+v*t) := by
    rcases hi with lo|up <;> rcases le_total v e with hv|hv
    · right; intro t ht; nlinarith only [hz,mul_nonneg (sub_nonneg.mpr (ht.2.trans lo)) (sub_nonneg.mpr hv)]
    · left; intro t ht; nlinarith only [hz,mul_nonneg (sub_nonneg.mpr (ht.2.trans lo)) (sub_nonneg.mpr hv)]
    · left; intro t ht; nlinarith only [hz,mul_nonneg (sub_nonneg.mpr (up.trans ht.1)) (sub_nonneg.mpr hv)]
    · right; intro t ht; nlinarith only [hz,mul_nonneg (sub_nonneg.mpr (up.trans ht.1)) (sub_nonneg.mpr hv)]
  refine ⟨c,hc,cmp a c ?_,cmp c b ?_⟩
  · by_cases ha : z ≤ a
    · exact Or.inr ha
    · exact Or.inl (max_le (le_of_not_ge ha) (min_le_right ..))
  · by_cases hb : b ≤ z
    · exact Or.inl hb
    · exact Or.inr ((le_min (le_of_not_ge hb) le_rfl).trans (le_max_right ..))

theorem insert_left_wall {L R : ℝ → ℝ} {a b : ℝ} (C : WallCover L R a b) (P V : ℝ) :
    WallCover (fun t => max (L t) (P+V*t)) R a b := by
  induction C with
  | leaf ha p v q e hL hR =>
    rename_i a b
    obtain ⟨c,hc,hl,hr⟩ := crossing_split a b p v P V ha
    have piece (i j : ℝ) (hij : i ≤ j) (sub : Icc i j ⊆ Icc a b)
        (hp : (∀ t ∈ Icc i j,p+v*t ≤ P+V*t) ∨ (∀ t ∈ Icc i j,P+V*t ≤ p+v*t)) :
        WallCover (fun t => max (L t) (P+V*t)) R i j := by
      rcases hp with h|h
      · exact .leaf hij P V q e (fun t ht => by rw [hL t (sub ht),max_eq_right (h t ht)])
          (fun t ht => hR t (sub ht))
      · exact .leaf hij p v q e (fun t ht => by rw [hL t (sub ht),max_eq_left (h t ht)])
          (fun t ht => hR t (sub ht))
    exact .join (piece a c hc.1 (Icc_subset_Icc_right hc.2) hl)
      (piece c b hc.2 (Icc_subset_Icc_left hc.1) hr)
  | join _ _ h j => exact .join h j

end KS.Stability