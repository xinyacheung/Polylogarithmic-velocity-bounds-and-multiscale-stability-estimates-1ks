import KS.Stability.JointWalls.ActiveTubeWidth
open Set Filter MeasureTheory
namespace KS.Stability
def jointWallInteriorOn (a b : ℝ) (L R : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | z.1∈Icc a b} ∩ jointWallInterior L R

theorem joint_wall_time_strip (a b : ℝ) : Convex ℝ {z : ℝ × ℝ | z.1∈Icc a b} := by
  intro x hx y hy k l hk hl one
  exact (convex_Icc a b) hx hy hk hl one

theorem joint_wall_local_affine_interior (a b : ℝ) (L R : ℝ → ℝ) (p v q e : ℝ)
    (line : ∀ t∈Icc a b,L t=p+v*t ∧ R t=q+e*t) : Convex ℝ (jointWallInteriorOn a b L R) := by
  have E : jointWallInteriorOn a b L R=
      {z : ℝ × ℝ | z.1∈Icc a b} ∩ jointWallInterior (fun t => p+v*t) (fun t => q+e*t) := by
    ext z
    by_cases hz : z.1∈Icc a b
    · simp [jointWallInteriorOn,jointWallInterior,(line z.1 hz).1,(line z.1 hz).2]
    · exact ⟨fun h => False.elim (hz h.1),fun h => False.elim (hz h.1)⟩
  rw [E]
  exact (joint_wall_time_strip a b).inter (joint_wall_affine_interior ..)

theorem joint_wall_local_clip_interior {a b : ℝ} (L R Lc Rc : ℝ → ℝ)
    (C : Convex ℝ (jointWallInteriorOn a b L R)) (o u W : ℝ)
    (clip : ∀ t∈Icc a b,Lc t=max (L t) (o+u*t-3*W) ∧ Rc t=min (R t) (o+u*t+3*W)) :
    Convex ℝ (jointWallInteriorOn a b Lc Rc) := by
  have E : jointWallInteriorOn a b Lc Rc=
      jointWallInteriorOn a b L R ∩ jointWallInterior (fun t => o-3*W+u*t) (fun t => o+3*W+u*t) := by
    ext z
    by_cases hz : z.1∈Icc a b
    · have h := clip _ hz
      simp only [jointWallInteriorOn,jointWallInterior,Set.mem_inter_iff,Set.mem_ofPred_eq,hz,true_and,h.1,h.2,max_lt_iff,lt_min_iff]
      rw [show o+u*z.1-3*W=o-3*W+u*z.1 by ring,show o+u*z.1+3*W=o+3*W+u*z.1 by ring]
      tauto
    · exact ⟨fun h => False.elim (hz h.1),fun h => False.elim (hz h.1.1)⟩
  rw [E]
  exact C.inter (joint_wall_affine_interior ..)

theorem joint_wall_finite_local_intersections {m : ℕ} (a b : ℝ) (L R : Fin (m+1) → ℝ → ℝ)
    (root : Convex ℝ (jointWallInteriorOn a b (L (Fin.last m)) (R (Fin.last m))))
    (clip : ∀ j : Fin m,∃ o u W : ℝ,∀ t∈Icc a b,L j.castSucc t=max (L j.succ t) (o+u*t-3*W) ∧
      R j.castSucc t=min (R j.succ t) (o+u*t+3*W)) : ∀ j,Convex ℝ (jointWallInteriorOn a b (L j) (R j)) := by
  intro i
  refine Fin.reverseInduction (motive:=fun j => Convex ℝ (jointWallInteriorOn a b (L j) (R j))) root (fun j old => ?_) i
  obtain ⟨o,u,W,H⟩ := clip j
  exact joint_wall_local_clip_interior _ _ _ _ old o u W H

/-- All input equalities and convexity may be restricted to the true
closed time window; arbitrary extensions of the wall carry no hypotheses. -/
theorem joint_wall_local_active_width (L D : ℝ → ℝ) (a b base vm ℓ u W : ℝ) (i j : ℤ)
    (ab : a≤b) (wa : 0<D a) (wb : 0<D b) (hℓ : 0<ℓ) (hw : 0<W)
    (C : Convex ℝ (jointWallInteriorOn a b L (fun t => L t+D t)))
    (cell : 4*ℓ≤W) (move : |u-vm| *(b-a)≤W/4) (near : (i-j).natAbs≤1)
    (recv : i∈motherGridIndices (L b) (D b) (base+vm*b) ℓ)
    (src : j∈motherGridIndices (L a) (D a) (base+vm*a) ℓ) :
    let o := base+(i:ℝ)*ℓ+ℓ/2+(vm-u)*b
    ∀ t∈Icc a b,max (L t) (o+u*t-3*W)<min (L t+D t) (o+u*t+3*W) := by
  classical
  intro o t ht
  let L' := fun t => if t∈Icc a b then L t else 0
  let D' := fun t => if t∈Icc a b then D t else 0
  have E : jointWallInterior L' (fun s => L' s+D' s)=jointWallInteriorOn a b L (fun s => L s+D s) := by
    ext z
    change (L' z.1<z.2 ∧ z.2<L' z.1+D' z.1) ↔ z.1∈Icc a b ∧ L z.1<z.2 ∧ z.2<L z.1+D z.1
    by_cases hz : z.1∈Icc a b
    · simp only [L',D',ite_eq_left hz,hz,true_and]
    · simp only [L',D',ite_eq_right hz,hz,false_and,zero_add,iff_false]
      exact fun h => (lt_asymm h.1 h.2)
  have ha : a∈Icc a b := ⟨le_rfl,ab⟩
  have hb : b∈Icc a b := ⟨ab,le_rfl⟩
  have F := joint_wall_active_tube_width L' D' a b base vm ℓ u W i j ab (by simpa only [D',ite_eq_left ha] using wa)
    (by simpa only [D',ite_eq_left hb] using wb) hℓ hw (E.symm ▸ C) cell move near (by simpa only [L',D',ite_eq_left hb] using recv)
    (by simpa only [L',D',ite_eq_left ha] using src) t ht
  simpa only [L',D',ite_eq_left ht] using F
end KS.Stability
