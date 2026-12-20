import KS.Stability.JointWalls.Nodes
open Set
namespace KS.Stability
def WallAffineOn (L R : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ p v q e : ℝ,∀ t∈Icc a b,L t=p+v*t ∧ R t=q+e*t
theorem WallAffineOn.mono {L R : ℝ → ℝ} {a b x y : ℝ}
    (h : WallAffineOn L R a b) (sub : Icc x y⊆Icc a b) : WallAffineOn L R x y := by
  obtain ⟨p,v,q,e,h⟩ := h
  exact ⟨p,v,q,e,fun t ht => h t (sub ht)⟩
private theorem extend_edge {m : ℕ} (L R : Fin (m+1) → ℝ → ℝ) {a b : ℝ}
    (C : WallCover (L (Fin.last m)) (R (Fin.last m)) a b)
    (old : ∀ j : Fin m,WallAffineOn (L j.castSucc) (R j.castSucc) a b) :
    FiniteWallWalk (fun x y => x≤y ∧ ∀ j,WallAffineOn (L j) (R j) x y) a b := by
  induction C with
  | leaf hab p v q e hL hR =>
    apply FiniteWallWalk.cons (b := _)
    · refine ⟨hab,Fin.lastCases ?_ old⟩
      exact ⟨p,v,q,e,fun t ht => ⟨hL t ht,hR t ht⟩⟩
    · exact .nil _
  | join U V ihU ihV =>
    exact (ihU (fun j => (old j).mono (Icc_subset_Icc_right V.ordered))).append
      (ihV (fun j => (old j).mono (Icc_subset_Icc_left U.ordered)))
private theorem walk_order {ι : Type*} {L R : ι → ℝ → ℝ} {a b : ℝ}
    (C : FiniteWallWalk (fun x y => x≤y ∧ ∀ j,WallAffineOn (L j) (R j) x y) a b) : a≤b := by
  induction C with
  | nil => exact le_rfl
  | cons h _ ih => exact h.1.trans ih
private theorem extend_walk {m : ℕ} (L R : Fin (m+1) → ℝ → ℝ) {a b : ℝ}
    (C : FiniteWallWalk (fun x y => x≤y ∧ ∀ j : Fin m,WallAffineOn (L j.castSucc) (R j.castSucc) x y) a b)
    (last : WallCover (L (Fin.last m)) (R (Fin.last m)) a b) :
    FiniteWallWalk (fun x y => x≤y ∧ ∀ j,WallAffineOn (L j) (R j) x y) a b := by
  induction C with
  | nil => exact .nil _
  | cons e tail ih =>
    have tailord := walk_order tail
    exact (extend_edge L R (last.onInterval le_rfl e.1 tailord) e.2).append
      (ih (last.onInterval e.1 tailord le_rfl))
/-- One chronological partition works simultaneously for the entire finite
ancestral chain, including repeated cuts and zero-duration leaves. -/
theorem joint_wall_ancestry_mesh {m : ℕ} (L R : Fin m → ℝ → ℝ) {a b : ℝ} (hab : a≤b)
    (covers : ∀ j,WallCover (L j) (R j) a b) :
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ),t 0=a ∧ t (Fin.last n)=b ∧ Monotone t ∧
      ∀ j (i : Fin n),WallAffineOn (L j) (R j) (t i.castSucc) (t i.succ) := by
  have C : FiniteWallWalk (fun x y => x≤y ∧ ∀ j,WallAffineOn (L j) (R j) x y) a b := by
    induction m with
    | zero => exact .cons ⟨hab,fun j => Fin.elim0 j⟩ (.nil _)
    | succ m ih =>
      exact extend_walk L R (ih (fun j => L j.castSucc) (fun j => R j.castSucc)
        (fun j => covers j.castSucc)) (covers (Fin.last m))
  obtain ⟨n,t,t0,tT,h⟩ := C.nodes
  exact ⟨n,t,t0,tT,Fin.monotone_iff_le_succ.mpr (fun i => (h i).1),fun j i => (h i).2 j⟩
end KS.Stability