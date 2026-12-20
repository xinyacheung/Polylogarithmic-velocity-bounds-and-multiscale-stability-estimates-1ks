import KS.Stability.JointWalls.RootChronology
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- All immediate descendants have the same characteristic window length.
This clock contains every full lower-level window and exactly one incomplete
terminal fragment, even when no complete window fits. -/
theorem joint_wall_child_chronology (a b h : ℝ) (ab : a≤b) (hp : 0<h) :
    ∃ (q : ℕ) (coarse : Fin (q+2) → ℝ),Monotone coarse ∧ coarse 0=a ∧ coarse (Fin.last (q+1))=b ∧
      (∀ i : Fin (q+1),coarse i.castSucc=a+(i.val:ℝ)*h) ∧
      (∀ i : Fin q,coarse i.succ.castSucc-coarse i.castSucc.castSucc=h) ∧
      b-coarse (Fin.last q).castSucc<h := by
  let H : ℝ≥0:=⟨b-a,sub_nonneg.mpr ab⟩
  obtain ⟨q,j,T,st,en,clock,mid,lens,rem⟩:=joint_wall_root_chronology H 0 h le_rfl H.property hp
  let c:=fun i : Fin (q+2)=>a+(j i.succ).val
  have monot : Monotone (fun i=>(j i).val) := Fin.monotone_iff_le_succ.mpr (fun i=>
    (le_add_of_nonneg_right (T i).property).trans (clock i).le)
  have ord : Monotone c:=fun i k le=>add_le_add (le_refl a) (monot (Fin.succ_le_succ_iff.mpr le))
  have C (i : Fin (q+1)) : c i.castSucc=a+(i.val:ℝ)*h:=by
    dsimp only [c];rw [mid,zero_add]
  have first : c 0=a:=by simpa only [Fin.castSucc_zero,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero] using C 0
  have last : c (Fin.last (q+1))=b:=by
    dsimp only [c];rw [Fin.succ_last,en];change a+(b-a)=b;ring
  refine ⟨q,c,ord,first,last,C,?_,?_⟩
  · intro i
    rw [C,C]
    change a+((i.val+1:ℕ):ℝ)*h-(a+(i.val:ℝ)*h)=h
    push_cast;ring
  · have R:=clock (Fin.last (q+1))
    have endt : (j (Fin.last (q+2))).val=b-a:=by rw [en];rfl
    change (j (Fin.last q).castSucc.succ).val+(T (Fin.last (q+1))).val=(j (Fin.last (q+2))).val at R
    dsimp only [c];linarith only [R,endt,rem]

/-- Lift the full-window clock through the *actual* marked fine mesh.
These indices can be fed directly to the native child-link theorem. -/
theorem joint_wall_lift_child_cuts {q n : ℕ} (coarse : Fin (q+2) → ℝ) (t : Fin (n+1) → ℝ)
    (lift : Fin (q+2) → Fin (n+1)) (h : ℝ) (start : lift 0=0) (ord : Monotone lift)
    (last : t (Fin.last n)=coarse (Fin.last (q+1))) (links : ∀ i,t (lift i)=coarse i)
    (duration : ∀ i : Fin q,coarse i.succ.castSucc-coarse i.castSucc.castSucc=h)
    (rem : coarse (Fin.last (q+1))-coarse (Fin.last q).castSucc<h) :
    let cut:=fun i : Fin (q+1)=>lift i.castSucc
    cut 0=0 ∧ Monotone cut ∧ (∀ i : Fin q,t (cut i.succ)-t (cut i.castSucc)=h) ∧
      t (Fin.last n)-t (cut (Fin.last q))≤h := by
  intro cut
  refine ⟨by simpa only [cut,Fin.castSucc_zero] using start,fun i j le=>ord (show i.castSucc≤j.castSucc from le),?_,?_⟩
  · intro i;dsimp only [cut];rw [links,links];exact duration i
  · dsimp only [cut];rw [last,links];exact rem.le
end KS.Stability