import KS.Stability.DeepWings.ActualStrongOccupancy
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Select the least minimizing phase on a compact physical phase range.
The sublevel sets of the selector are obtained by projecting compact
pieces of the true minimizer graph. In particular crossing minimizers
do not cause a measurable-selection assumption in the time integral. -/
theorem actual_deep_wing_measurable_least_phase (F : ℝ → ℝ → ℝ)
    (Fc : Continuous (Function.uncurry F)) (a b l r : ℝ) (lr : l≤r) :
    ∃ p : ℝ → ℝ,Measurable p ∧ ∀ t∈Icc a b,p t∈Icc l r ∧
      (∀ y∈Icc l r,F t (p t)≤F t y) ∧
      ∀ y∈Icc l r,(∀ z∈Icc l r,F t y≤F t z) → p t≤y := by
  classical
  let S := fun t => Icc l r∩{y | ∀ w∈Icc l r,F t y≤F t w}
  have SC (t : ℝ) : IsCompact (S t) := by
    have H : Continuous (F t) := Fc.comp (continuous_const.prodMk continuous_id)
    have E : IsClosed {y | ∀ w∈Icc l r,F t y≤F t w} := by
      have eq : {y | ∀ w∈Icc l r,F t y≤F t w}=
          ⋂ w∈Icc l r,{y | F t y≤F t w} := by ext y; simp
      rw [eq]
      exact isClosed_iInter (fun w => isClosed_iInter (fun _ => isClosed_le H continuous_const))
    exact isCompact_Icc.inter_right E
  have non (t : ℝ) : (S t).Nonempty := by
    have H : Continuous (F t) := Fc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y,hy,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr) H.continuousOn
    exact ⟨y,hy,fun w hw => least hw⟩
  let p := fun t => Classical.choose ((SC t).exists_isLeast (non t))
  have pmin (t : ℝ) : IsLeast (S t) (p t) :=
    Classical.choose_spec ((SC t).exists_isLeast (non t))
  let z := fun t => if t∈Icc a b then p t else l
  have G (q : ℝ) : IsCompact
      ({w : ℝ×ℝ | w.2≤q} ∩ ((Icc a b ×ˢ Icc l r)∩
        {w : ℝ×ℝ | ∀ u∈Icc l r,F w.1 w.2≤F w.1 u})) := by
    have Cg : IsClosed {w : ℝ×ℝ | ∀ u∈Icc l r,F w.1 w.2≤F w.1 u} := by
      have eq : {w : ℝ×ℝ | ∀ u∈Icc l r,F w.1 w.2≤F w.1 u} =
          ⋂ u∈Icc l r,{w : ℝ×ℝ | F w.1 w.2≤F w.1 u} := by ext w; simp
      rw [eq]
      exact isClosed_iInter (fun u => isClosed_iInter (fun _ =>
        isClosed_le Fc (Fc.comp (continuous_fst.prodMk continuous_const))))
    exact ((isCompact_Icc.prod isCompact_Icc).inter_right Cg).inter_left
      (isClosed_le continuous_snd continuous_const)
  have meas : Measurable z := by
    apply measurable_of_Iic
    intro q
    let B := {w : ℝ×ℝ | w.2≤q} ∩ ((Icc a b ×ˢ Icc l r)∩
        {w : ℝ×ℝ | ∀ u∈Icc l r,F w.1 w.2≤F w.1 u})
    have Bc : IsCompact (Prod.fst '' B) := (G q).image continuous_fst
    have eq : z⁻¹' Iic q = Prod.fst '' B ∪ ((Icc a b)ᶜ ∩ {t : ℝ | l≤q}) := by
      ext t
      by_cases ht : t∈Icc a b
      · change (ite (t∈Icc a b) (p t) l ≤ q) ↔ _
        rw [ite_eq_left ht]
        constructor
        · intro h
          exact Or.inl ⟨(t,p t),⟨h,⟨ht,(pmin t).1.1⟩,(pmin t).1.2⟩,rfl⟩
        · rintro (⟨⟨t,y⟩,⟨hq,⟨⟨_,hy⟩,hm⟩⟩,rfl⟩|⟨ht',_⟩)
          · exact ((pmin t).2 ⟨hy,hm⟩).trans hq
          · exact (ht' ht).elim
      · change (ite (t∈Icc a b) (p t) l ≤ q) ↔ _
        rw [ite_eq_right ht]
        constructor
        · intro h
          exact Or.inr ⟨ht,h⟩
        · rintro (⟨⟨t,y⟩,⟨_,⟨⟨hwin,_⟩,_⟩⟩,rfl⟩|⟨_,H⟩)
          · exact (ht hwin).elim
          · exact H
    rw [eq]
    exact Bc.isClosed.measurableSet.union (measurableSet_Icc.compl.inter
      (by by_cases h : l≤q <;> simp [h]))
  refine ⟨z,meas,?_⟩
  intro t ht
  change (if t∈Icc a b then p t else l)∈Icc l r ∧ _
  simp only [z,ite_eq_left ht]
  exact ⟨(pmin t).1.1,(pmin t).1.2,fun y hy hm => (pmin t).2 ⟨hy,hm⟩⟩

end KS.Stability
