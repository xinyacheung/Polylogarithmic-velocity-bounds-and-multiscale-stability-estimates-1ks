import KS.Stability.JointWalls.Cover
open Set
namespace KS.Stability
private theorem same_affine_of_mid {a b p v q e : ℝ} (ab : a≤b)
    (lo : q+e*a≤p+v*a) (hi : q+e*b≤p+v*b)
    (mid : p+v*((a+b)/2)=q+e*((a+b)/2)) :
    ∀ x∈Icc a b,p+v*x=q+e*x := by
  have ea : p+v*a=q+e*a := by nlinarith only [lo,hi,mid]
  have eb : p+v*b=q+e*b := by nlinarith only [lo,hi,mid]
  intro x hx
  rcases ab.eq_or_lt with same|strict
  · have eq : x=a := le_antisymm (hx.2.trans_eq same.symm) hx.1
    simpa [eq] using ea
  have zero : (v-e)*(b-a)=0 := by nlinarith only [ea,eb]
  have vel := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr strict.ne')
  have ve : v=e := sub_eq_zero.mp vel
  rw [ve] at ea ⊢
  linarith only [ea]

/-- On a common affine leaf, max clipping selects one branch throughout,
including when either end is the crossing point. -/
theorem joint_wall_max_branch {a b p v q e c u : ℝ} (ab : a≤b)
    (clipped : ∀ t∈Icc a b,c+u*t=max (p+v*t) (q+e*t)) :
    (∀ t∈Icc a b,c+u*t=p+v*t) ∨ ∀ t∈Icc a b,c+u*t=q+e*t := by
  let m := (a+b)/2
  have hm : m∈Icc a b := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  have ha := clipped a ⟨le_rfl,ab⟩
  have hb := clipped b ⟨ab,le_rfl⟩
  rcases le_total (q+e*m) (p+v*m) with h|h
  · exact Or.inl (same_affine_of_mid ab ((le_max_left ..).trans_eq ha.symm)
      ((le_max_left ..).trans_eq hb.symm) ((clipped m hm).trans (max_eq_left h)))
  · exact Or.inr (same_affine_of_mid ab ((le_max_right ..).trans_eq ha.symm)
      ((le_max_right ..).trans_eq hb.symm) ((clipped m hm).trans (max_eq_right h)))

theorem joint_wall_min_branch {a b p v q e c u : ℝ} (ab : a≤b)
    (clipped : ∀ t∈Icc a b,c+u*t=min (p+v*t) (q+e*t)) :
    (∀ t∈Icc a b,c+u*t=p+v*t) ∨ ∀ t∈Icc a b,c+u*t=q+e*t := by
  have h := @joint_wall_max_branch a b (-p) (-v) (-q) (-e) (-c) (-u) ab (by
    intro t ht
    rw [show -c+-u*t= -(c+u*t) by ring,clipped t ht,
      show -p+-v*t= -(p+v*t) by ring,show -q+-e*t= -(q+e*t) by ring]
    rcases le_total (p+v*t) (q+e*t) with hv|hv
    · rw [min_eq_left hv,max_eq_left (neg_le_neg hv)]
    · rw [min_eq_right hv,max_eq_right (neg_le_neg hv)])
  rcases h with l|r
  · left; intro t ht; linarith only [l t ht]
  · right; intro t ht; linarith only [r t ht]
end KS.Stability