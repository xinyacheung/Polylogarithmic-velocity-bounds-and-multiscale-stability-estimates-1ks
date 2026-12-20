import KS.Stability.SeparatedScales.ReceiverCoarseFeet
open Set MeasureTheory
namespace KS.Stability

/-- Strength expressed at two actual same-time minimizing feet. A lone
persistent strong mark is allowed by this event. -/
def receiverStrongFeet (H : ℝ→ℝ→ℝ) (s t a b h D : ℝ) (u x : ℝ) : Prop :=
  u∈Icc s t ∧ ∃ v∈Icc a b,∃ w∈Icc a b,D≤w-v ∧
    (∀ y∈Icc a b,shallowForesightAction (H u) h x v≤shallowForesightAction (H u) h x y) ∧
    ∀ y∈Icc a b,shallowForesightAction (H u) h x w≤shallowForesightAction (H u) h x y

theorem separated_scale_receiver_strong_event (H : ℝ→ℝ→ℝ) (Z : ℝ→ℝ) {s t a b h D : ℝ}
    (HC : ContinuousOn (Function.uncurry H) (Icc s t ×ˢ Icc a b))
    (zc : ContinuousOn Z (Icc s t)) :
    IsClosed {u | receiverStrongFeet H s t a b h D u (Z u)} := by
  let P:=(Icc s t) × (Icc a b) × (Icc a b)
  let time : P→ℝ := fun q=>q.1
  let l : P→ℝ := fun q=>q.2.1
  let r : P→ℝ := fun q=>q.2.2
  have tc : Continuous time := continuous_subtype_val.comp continuous_fst
  have lc : Continuous l := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have rc : Continuous r := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have xc : Continuous (fun q:P=>Z (time q)) := zc.comp_continuous tc (fun q=>q.1.property)
  let A:=fun (f : P→ℝ) (q : P)=>shallowForesightAction (H (time q)) h (Z (time q)) (f q)
  have act (f : P→ℝ) (fc : Continuous f) (fr : ∀ q,f q∈Icc a b) : Continuous (A f) := by
    have Hc : Continuous (fun q:P=>H (time q) (f q)) :=
      HC.comp_continuous (tc.prodMk fc) (fun q=>⟨q.1.property,fr q⟩)
    exact Hc.add (((xc.sub fc).pow 2).div_const _)
  let B : Set P:={q | D≤r q-l q ∧ (∀ y∈Icc a b,A l q≤A (fun _=>y) q) ∧ ∀ y∈Icc a b,A r q≤A (fun _=>y) q}
  have good (f : P→ℝ) (fc : Continuous f) (fr : ∀ q,f q∈Icc a b) :
      IsClosed {q | ∀ y∈Icc a b,A f q≤A (fun _=>y) q} := by
    rw [show {q | ∀ y∈Icc a b,A f q≤A (fun _=>y) q}=(⋂ y,⋂ (_ : y∈Icc a b),{q | A f q≤A (fun _=>y) q}) by ext q;simp]
    exact isClosed_iInter fun y=>isClosed_iInter fun hy=>isClosed_le (act f fc fr) (act _ continuous_const (fun _=>hy))
  have cb : IsClosed B := (isClosed_le continuous_const (rc.sub lc)).inter
    ((good l lc (fun q=>q.2.1.property)).inter (good r rc (fun q=>q.2.2.property)))
  have eq : time '' B={u | receiverStrongFeet H s t a b h D u (Z u)} := by
    ext u
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.1.property,l q,q.2.1.property,r q,q.2.2.property,hq⟩
    · rintro ⟨ut,v,hv,w,hw,rest⟩
      exact ⟨(⟨u,ut⟩,⟨v,hv⟩,⟨w,hw⟩),rest,rfl⟩
  rw [←eq];exact (cb.isCompact.image tc).isClosed

end KS.Stability
