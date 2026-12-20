import KS.Stability.JointWalls.Nodes
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Refining each physical time block separately gives one common grid
with an explicit monotone lift of all prescribed complete-window cuts,
including repeated cuts. No fine edge straddles a marked time. -/
theorem joint_wall_refine_marked_clock {q : ℕ} (coarse : Fin (q+1) → ℝ) (ord : Monotone coarse)
    (E : ℝ → ℝ → Prop)
    (segments : ∀ i : Fin q,∃ (n : ℕ) (u : Fin (n+1) → ℝ),u 0=coarse i.castSucc ∧
      u (Fin.last n)=coarse i.succ ∧ Monotone u ∧ ∀ k : Fin n,E (u k.castSucc) (u k.succ)) :
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ) (cut : Fin (q+1) → Fin (n+1)),
      t 0=coarse 0 ∧ t (Fin.last n)=coarse (Fin.last q) ∧ Monotone t ∧
      cut 0=0 ∧ Monotone cut ∧ (∀ i,t (cut i)=coarse i) ∧ ∀ k : Fin n,E (t k.castSucc) (t k.succ) := by
  classical
  let F:=fun x y : ℝ=>x≤y ∧ E x y ∧ ∀ s : Fin (q+1),y≤coarse s ∨ coarse s≤x
  have blocks (i : Fin q) : FiniteWallWalk F (coarse i.castSucc) (coarse i.succ) := by
    obtain ⟨n,u,start,last,mono,small⟩:=segments i
    have upto (k : Fin (n+1)) : FiniteWallWalk F (u 0) (u k):=by
      induction k using Fin.induction with
      | zero => exact .nil _
      | succ k ih =>
        apply ih.append
        apply FiniteWallWalk.cons (b:=u k.succ) _ (.nil _)
        refine ⟨mono (Fin.castSucc_le_succ k),small k,?_⟩
        intro s
        by_cases le : s ≤ i.castSucc
        · exact Or.inr ((ord le).trans (start ▸ mono (Fin.zero_le k.castSucc)))
        · have next : i.succ≤s:=by have h:=Fin.lt_def.mp (lt_of_not_ge le);exact h
          exact Or.inl ((last ▸ mono (Fin.le_last k.succ)).trans (ord next))
    simpa only [start,last] using upto (Fin.last n)
  have upto (i : Fin (q+1)) : FiniteWallWalk F (coarse 0) (coarse i) := by
    induction i using Fin.induction with
    | zero => exact .nil _
    | succ i ih => exact ih.append (blocks i)
  obtain ⟨n,t,start,last,good⟩:=(upto (Fin.last q)).nodes
  have mono:=Fin.monotone_iff_le_succ.mpr (fun k=>(good k).1)
  have hit (s : Fin (q+1)) : ∃ k,t k=coarse s := by
    have past (k : Fin (n+1)) : t k<coarse s ∨ ∃ i,t i=coarse s:=by
      induction k using Fin.induction with
      | zero =>
        rcases lt_or_eq_of_le (start.trans_le (ord (Fin.zero_le s))) with lt|eqn
        · exact Or.inl lt
        · exact Or.inr ⟨0,eqn⟩
      | succ k ih =>
        rcases ih with lt|seen
        · rcases (good k).2.2 s with le|bad
          · rcases lt_or_eq_of_le le with h|h
            · exact Or.inl h
            · exact Or.inr ⟨k.succ,h⟩
          · exact False.elim (lt.not_ge bad)
        · exact Or.inr seen
    exact (past (Fin.last n)).resolve_left (not_lt.mpr ((ord (Fin.le_last s)).trans_eq last.symm))
  let lookup (x : ℝ) : Fin (n+1):=if x=t 0 then 0 else if h : ∃ i,t i=x then h.choose else 0
  let cut:=fun i=>lookup (coarse i)
  have eqn (i : Fin (q+1)) : t (cut i)=coarse i := by
    by_cases h : coarse i=t 0
    · simp [cut,lookup,h]
    · simp only [cut,lookup,ite_eq_right h,dite_eq_left (hit i)]
      exact (hit i).choose_spec
  refine ⟨n,t,cut,start,last,mono,by simp [cut,lookup,start],?_,eqn,fun k=>(good k).2.1⟩
  intro i j ij
  rcases lt_or_eq_of_le (ord ij) with lt|eqt
  · by_contra! h
    exact lt.not_ge ((eqn j).symm.trans_le ((mono h.le).trans_eq (eqn i)))
  · exact (congrArg lookup eqt).le
end KS.Stability
