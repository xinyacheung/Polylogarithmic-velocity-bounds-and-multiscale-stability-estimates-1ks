import KS.Stability.JointWalls.RootChronology
import KS.Stability.JointWalls.AncestryMesh
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem walk_between_nodes {E : ℝ → ℝ → Prop} {n : ℕ} (t : Fin (n+1) → ℝ)
    (link : ∀ i : Fin n,FiniteWallWalk E (t i.castSucc) (t i.succ)) :
    FiniteWallWalk E (t 0) (t (Fin.last n)) := by
  have P (i : Fin (n+1)) : FiniteWallWalk E (t 0) (t i) := by
    induction i using Fin.induction with
    | zero => exact .nil _
    | succ i ih => exact ih.append (link i)
  exact P _

private theorem short_walk (a b δ : ℝ) (ab : a≤b) (dp : 0<δ)
    (E : ℝ → ℝ → Prop) (edge : ∀ x y, a≤x → x≤y → y≤b → y-x≤δ → E x y) :
    FiniteWallWalk E a b := by
  let H : ℝ≥0 := ⟨b-a,sub_nonneg.mpr ab⟩
  obtain ⟨q,j,T,st,en,t,mid,lens,rem⟩:=joint_wall_root_chronology H 0 δ le_rfl H.property dp
  let clock:=fun i=>a+(j i).val
  have first : clock 0=a := by dsimp only [clock];rw [st];exact add_zero _
  have last : clock (Fin.last (q+2))=b := by dsimp only [clock];rw [en];change a+(b-a)=b;ring
  have lower (i) : a≤clock i:=le_add_of_nonneg_right (j i).property.1
  have upper (i) : clock i≤b:=by have bound:=(j i).property.2;change (j i).val≤b-a at bound;exact le_sub_iff_add_le'.mp bound
  have dur (i : Fin (q+2)) : (T i).val≤δ := by
    refine Fin.cases ?_ (fun u=>?_) i
    · have h:=t 0
      have m:=mid (0:Fin (q+1))
      have z : (j 0).val=0:=by rw [st];rfl
      change (j 0).val+(T 0).val=(j (0:Fin (q+2)).succ).val at h
      simp only [Fin.castSucc_zero,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero] at m
      linarith only [h,m,z,dp]
    · refine Fin.lastCases rem.le (fun i=>(lens i).le) u
  have walk:=walk_between_nodes (E:=E) clock (fun i=>by
    have dt : clock i.succ-clock i.castSucc=(T i).val:=by dsimp only [clock];linarith only [t i]
    exact .cons (edge _ _ (lower _) (by have hp:=(T i).property;linarith only [dt,hp]) (upper _) (dt.le.trans (dur i))) (.nil _))
  rwa [first,last] at walk

/-- Refine all moving finite walls into a single sequence on which neither
physical wall travels more than the chosen spatial margin. The number
of cuts may depend on the absolute laboratory speed. -/
theorem joint_wall_small_movement_mesh {m : ℕ} (L R : Fin m → ℝ → ℝ)
    {a b ρ : ℝ} (ab : a≤b) (rp : 0<ρ) (covers : ∀ i,WallCover (L i) (R i) a b) :
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ),t 0=a ∧ t (Fin.last n)=b ∧ Monotone t ∧
      ∀ j (i : Fin n),∃ p v q e : ℝ,
        |v| * (t i.succ-t i.castSucc)≤ρ ∧ |e| * (t i.succ-t i.castSucc)≤ρ ∧
        ∀ s∈Icc (t i.castSucc) (t i.succ),L j s=p+v*s ∧ R j s=q+e*s := by
  obtain ⟨n,t,st,en,ord,aff⟩:=joint_wall_ancestry_mesh L R ab covers
  let E:=fun x y : ℝ=>x≤y ∧ ∀ j,∃ p v q e : ℝ,|v| * (y-x)≤ρ ∧ |e| * (y-x)≤ρ ∧ ∀ s∈Icc x y,L j s=p+v*s ∧ R j s=q+e*s
  have walk:=walk_between_nodes (E:=E) t (fun i=>by
    choose p v q e h using (fun j=>aff j i)
    let K:=1+∑ j, (|v j|+|e j|)
    have Kp : 0<K:=by dsimp only [K];positivity
    apply short_walk _ _ (ρ/K) (ord (Fin.castSucc_le_succ i)) (div_pos rp Kp)
    intro x y ax xy yb small
    refine ⟨xy,?_⟩
    intro j
    have add : |v j|+|e j|≤∑ j, (|v j|+|e j|) :=
      Finset.single_le_sum (f:=fun i=>|v i|+|e i|) (fun _ _=>by positivity) (Finset.mem_univ _)
    have fee (w : ℝ) (le : |w|≤K) : |w| * (y-x)≤ρ :=
      (mul_le_mul le small (sub_nonneg.mpr xy) Kp.le).trans_eq (by field_simp [Kp.ne'])
    refine ⟨p j,v j,q j,e j,fee _ (by dsimp only [K];linarith only [add,abs_nonneg (e j)]),
      fee _ (by dsimp only [K];linarith only [add,abs_nonneg (v j)]),fun s hs=>h j s ⟨ax.trans hs.1,hs.2.trans yb⟩⟩)
  rw [st,en] at walk
  obtain ⟨k,clock,c0,cT,es⟩:=walk.nodes
  refine ⟨k,clock,c0,cT,Fin.monotone_iff_le_succ.mpr (fun i=>(es i).1),fun j i=>(es i).2 j⟩
end KS.Stability