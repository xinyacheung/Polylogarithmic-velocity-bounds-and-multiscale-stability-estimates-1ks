import KS.Stability.DeepWings.ActualForesightPath
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- On a closed receiving window, the times at which an actual finite
Hopf–Lax minimizer has a prescribed strong two-foot spread form a compact
set. This avoids choosing a measurable individual branch at crossings. -/
theorem actual_deep_wing_compact_strong_times
    (H : ℝ → ℝ → ℝ) (Z : ℝ → ℝ) (hc : Continuous (Function.uncurry H))
    (zc : Continuous Z) (s t a b h A : ℝ) :
    IsCompact {τ : ℝ | τ∈Icc s t ∧ ∃ l∈Icc a b,∃ r∈Icc a b,
      A≤r-l ∧ (∀ x∈Icc a b,shallowForesightAction (H τ) h (Z τ) l≤shallowForesightAction (H τ) h (Z τ) x) ∧
        ∀ x∈Icc a b,shallowForesightAction (H τ) h (Z τ) r≤shallowForesightAction (H τ) h (Z τ) x} := by
  let boxed : Set (ℝ × (ℝ × ℝ)) := Icc s t ×ˢ (Icc a b ×ˢ Icc a b)
  let L := fun p : ℝ × (ℝ × ℝ) => p.2.1
  let R := fun p : ℝ × (ℝ × ℝ) => p.2.2
  let action := fun f : (ℝ × (ℝ × ℝ)) → ℝ => fun q =>
    shallowForesightAction (H q.1) h (Z q.1) (f q)
  have ac (f : (ℝ × (ℝ × ℝ)) → ℝ) (fc : Continuous f) : Continuous (action f) := by
    have hc' : Continuous (fun q : ℝ × (ℝ × ℝ) => H q.1 (f q)) :=
      hc.comp (continuous_fst.prodMk fc)
    have zc' := zc.comp (continuous_fst : Continuous (Prod.fst : ℝ × (ℝ × ℝ) → ℝ))
    exact hc'.add (((zc'.sub fc).pow 2).div_const _)
  let D : Set (ℝ × (ℝ × ℝ)) := {p | A≤R p-L p} ∩
    (⋂ x∈Icc a b,{p | action L p≤action (fun _ => x) p}) ∩
    (⋂ x∈Icc a b,{p | action R p≤action (fun _ => x) p})
  have Lc : Continuous L := continuous_fst.comp continuous_snd
  have Rc : Continuous R := continuous_snd.comp continuous_snd
  have Dc : IsClosed D :=
    ((isClosed_le continuous_const (Rc.sub Lc)).inter
      (isClosed_iInter (fun x => isClosed_iInter (fun _ => isClosed_le (ac L Lc) (ac _ continuous_const))))).inter
      (isClosed_iInter (fun x => isClosed_iInter (fun _ => isClosed_le (ac R Rc) (ac _ continuous_const))))
  have C : IsCompact (boxed∩D) := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right Dc
  have eq : {τ : ℝ | τ∈Icc s t ∧ ∃ l∈Icc a b,∃ r∈Icc a b,
      A≤r-l ∧ (∀ x∈Icc a b,shallowForesightAction (H τ) h (Z τ) l≤shallowForesightAction (H τ) h (Z τ) x) ∧
        ∀ x∈Icc a b,shallowForesightAction (H τ) h (Z τ) r≤shallowForesightAction (H τ) h (Z τ) x}
      = Prod.fst '' (boxed∩D) := by
    ext τ
    constructor
    · rintro ⟨ht,l,hl,r,hr,wide,lm,rm⟩
      exact ⟨(τ,l,r),⟨⟨ht,hl,hr⟩,⟨wide,mem_iInter.mpr (fun x => mem_iInter.mpr (lm x))⟩,
        mem_iInter.mpr (fun x => mem_iInter.mpr (rm x))⟩,rfl⟩
    · rintro ⟨⟨τ,l,r⟩,⟨⟨ht,hl,hr⟩,⟨wide,lm⟩,rm⟩,rfl⟩
      exact ⟨ht,l,hl,r,hr,wide,fun x hx => mem_iInter.mp (mem_iInter.mp lm x) hx,
        fun x hx => mem_iInter.mp (mem_iInter.mp rm x) hx⟩
  rw [eq]
  exact C.image continuous_fst

end KS.Stability
