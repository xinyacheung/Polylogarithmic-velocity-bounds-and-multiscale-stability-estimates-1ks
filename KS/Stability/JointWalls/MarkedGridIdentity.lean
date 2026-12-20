import KS.Stability.JointWalls.AbsoluteSubwindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Equal physical times along the same canonical grid represent the same
prefix operator even when the mesh contains zero-duration cells. -/
theorem joint_wall_equal_time_prefix {φ : H1} {hφ} {m : ℕ} {M : ℝ}
    (t : Fin (m+1) → ℝ) (span : Fin m → ℝ≥0)
    (U : (i : Fin m) → CanonicalWallCell φ hφ (t i.castSucc) (span i) M)
    (ord : Monotone t) (clock : ∀ i,t i.castSucc+(span i).val=t i.succ)
    (p q : Fin (m+1)) (pq : p≤q) (same : t p=t q) :
    wallForwardNodes (fun i=>(U i).S) q=wallForwardNodes (fun i=>(U i).S) p := by
  let F:=wallForwardNodes (fun i=>(U i).S)
  have step (i : Fin m) (zero : t i.castSucc=t i.succ) : F i.succ=F i.castSucc:=by
    have dur : (span i).val=0:=by linarith only [clock i,zero]
    have eqt : terminalTime (span i)=initialTime (span i):=Subtype.ext dur
    apply ContinuousLinearMap.ext
    intro x
    have act:=(U i).forward (F i.castSucc x)
    rw [eqt] at act
    exact act.symm.trans (((U i).W (F i.castSucc x)).initial)
  have work (i : Fin (m+1)) : p ≤ i → t p=t i → F i=F p:=by
    induction i using Fin.induction with
    | zero =>
      intro le _
      exact congrArg F (le_antisymm (Fin.zero_le p) le)
    | succ i ih =>
      intro le et
      rcases lt_or_eq_of_le le with lt|eqt
      · have pc : p ≤ i.castSucc:=by have h:=Fin.lt_def.mp lt;exact Nat.lt_succ_iff.mp h
        have ec : t p=t i.castSucc:=le_antisymm (ord pc) ((ord (Fin.castSucc_le_succ i)).trans_eq et.symm)
        exact (step i (ec.symm.trans et)).trans (ih pc ec)
      · exact congrArg F eqt.symm
  exact work q pq same

/-- Two native chronological products over the same moving walls agree
when the fine grid contains each coarse node. Marked terminal duplicates
are allowed. This is an equality of maps for every possible datum. -/
theorem joint_wall_marked_grid_identity {φ : H1} {hφ} {m n : ℕ} {M N : ℝ}
    (s : Fin (n+1) → ℝ) (span : Fin n → ℝ≥0)
    (V : (i : Fin n) → CanonicalWallCell φ hφ (s i.castSucc) (span i) M)
    (t : Fin (m+1) → ℝ) (dt : Fin m → ℝ≥0)
    (U : (i : Fin m) → CanonicalWallCell φ hφ (t i.castSucc) (dt i) N)
    (cut : Fin (n+1) → Fin (m+1)) (c0 : cut 0=0) (co : Monotone cut)
    (tord : Monotone t) (sa : 0<s 0) (stamp : ∀ i,t (cut i)=s i)
    (endtime : t (Fin.last m)=s (Fin.last n))
    (clock : ∀ i,t i.castSucc+(dt i).val=t i.succ) (localclock : ∀ i,s i.castSucc+(span i).val=s i.succ)
    (wide : ∀ i z,0<affineWall (span i) (V i).d (V i).e z)
    (wall : ∀ c : Fin n,∀ i : Fin m,cut c.castSucc ≤ i.castSucc → i.succ≤cut c.succ → ∀ r∈Icc (0:ℝ) (dt i).val,
      (U i).l+(U i).v*r=(V c).l+(V c).v*((t i.castSucc-s c.castSucc)+r) ∧
      (U i).d+(U i).e*r=(V c).d+(V c).e*((t i.castSucc-s c.castSucc)+r)) :
    wallForwardNodes (fun i=>(V i).S) (Fin.last n)=wallForwardNodes (fun i=>(U i).S) (Fin.last m) := by
  have eqn (c : Fin n) : (V c).S=jointWallSlice (fun i=>(U i).S) (cut c.castSucc) (cut c.succ) := by
    obtain ⟨W,hl,hd,hv,he,hS⟩:=joint_wall_rebase_cell (V c) (stamp c.castSucc).symm
    rw [←hS]
    refine joint_wall_absolute_subwindow t dt U _ _ tord (co (Fin.castSucc_le_succ c)) ?_ clock
      (span c) ?_ W ?_ ?_
    · exact (sa.trans_le ((stamp 0).symm.trans_le (tord (co (Fin.zero_le c.castSucc)))))
    · rw [stamp,stamp];linarith only [localclock c]
    · rw [hd,he];exact wide c
    · rw [hl,hd,hv,he,stamp];exact wall c
  have node (c : Fin (n+1)) (x : CellL2) :
      wallForwardNodes (fun i=>(V i).S) c x=wallForwardNodes (fun i=>(U i).S) (cut c) x := by
    induction c using Fin.induction with
    | zero => rw [c0];rfl
    | succ c ih =>
      change (V c).S (wallForwardNodes (fun i=>(V i).S) c.castSucc x)=_
      rw [ih,eqn]
      exact joint_wall_slice_prefix _ _ _ (co (Fin.castSucc_le_succ c)) x
  have terminal:=joint_wall_equal_time_prefix t dt U tord clock (cut (Fin.last n)) (Fin.last m)
    (Fin.le_last _) ((stamp _).trans endtime.symm)
  rw [terminal]
  apply ContinuousLinearMap.ext
  exact node _
end KS.Stability