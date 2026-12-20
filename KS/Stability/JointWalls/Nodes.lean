import KS.Stability.JointWalls.Cover
open Set
namespace KS.Stability
inductive FiniteWallWalk (Edge : ℝ → ℝ → Prop) : ℝ → ℝ → Prop
  | nil (a) : FiniteWallWalk Edge a a
  | cons {a b c} : Edge a b → FiniteWallWalk Edge b c → FiniteWallWalk Edge a c
theorem FiniteWallWalk.append {E : ℝ → ℝ → Prop} {a b c : ℝ} (p : FiniteWallWalk E a b) (q : FiniteWallWalk E b c) :
    FiniteWallWalk E a c := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)
theorem FiniteWallWalk.nodes {E : ℝ → ℝ → Prop} {a b : ℝ} (p : FiniteWallWalk E a b) :
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ),t 0=a ∧ t (Fin.last n)=b ∧ ∀ i : Fin n,E (t i.castSucc) (t i.succ) := by
  induction p with
  | nil a => exact ⟨0,fun _ => a,rfl,rfl,Fin.elim0⟩
  | @cons a m b h _ ih =>
    obtain ⟨n,t,ht,hb,hs⟩ := ih
    refine ⟨n+1,Fin.cons a t,by simp,?_,?_⟩
    · rwa [←Fin.succ_last n,Fin.cons_succ]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [ht] using h
      · simpa only [←Fin.succ_castSucc,Fin.cons_succ] using hs j

def CommonAffineEdge (lc rc lm rm : ℝ → ℝ) (a b : ℝ) : Prop :=
  a≤b ∧ ∃ p v q e P V Q E : ℝ,
  ∀ t∈Icc a b,lc t=p+v*t ∧ rc t=q+e*t ∧ lm t=P+V*t ∧ rm t=Q+E*t

theorem joint_wall_nodes {lc rc lm rm : ℝ → ℝ} {a b : ℝ}
    (cover : JointWallCover lc rc lm rm a b) :
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ),t 0=a ∧ t (Fin.last n)=b ∧ Monotone t ∧
      ∀ i : Fin n,CommonAffineEdge lc rc lm rm (t i.castSucc) (t i.succ) := by
  have K : FiniteWallWalk (CommonAffineEdge lc rc lm rm) a b := by
    induction cover with
    | leaf ab p v q e P V Q E hl hr hL hR =>
      exact .cons ⟨ab,p,v,q,e,P,V,Q,E,fun t ht => ⟨hl t ht,hr t ht,hL t ht,hR t ht⟩⟩ (.nil _)
    | join _ _ ihU ihV => exact ihU.append ihV
  obtain ⟨n,t,h0,hT,h⟩ := K.nodes
  exact ⟨n,t,h0,hT,Fin.monotone_iff_le_succ.mpr (fun i => (h i).1),h⟩
end KS.Stability