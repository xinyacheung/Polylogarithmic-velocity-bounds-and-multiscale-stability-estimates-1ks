import KS.Stability.JointWalls.MarkedClock
import Mathlib.Data.Finset.Sort
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Simultaneously mark the original mother's cell boundaries and all
complete-window cuts of its receiving children. Both clocks are lifted into
the very same sorted grid, including repeated physical times. -/
theorem joint_wall_two_marked_clocks {m n : ℕ} (t : Fin (m+1) → ℝ) (s : Fin (n+1) → ℝ)
    (to₁ : Monotone t) (so : Monotone s) (st : t 0=s 0) (en : t (Fin.last m)=s (Fin.last n)) :
    ∃ (k : ℕ) (u : Fin (k+1) → ℝ) (a : Fin (m+1) → Fin (k+1)) (b : Fin (n+1) → Fin (k+1)),
      StrictMono u ∧ Monotone a ∧ Monotone b ∧ a 0=0 ∧ b 0=0 ∧
      a (Fin.last m)=Fin.last k ∧ b (Fin.last n)=Fin.last k ∧
      (∀ i,u (a i)=t i) ∧ (∀ i,u (b i)=s i) := by
  classical
  let Z:=Finset.univ.image t∪Finset.univ.image s
  have ht (i) : t i∈Z:=Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hs (i) : s i∈Z:=Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have cp:=Finset.card_pos.mpr (show Z.Nonempty from ⟨_,ht 0⟩)
  let k:=Z.card-1
  have card : Z.card=k+1:=by dsimp only [k];omega
  let e:=Z.orderIsoOfFin card
  let u:=fun j=>(e j).val
  let a:=fun i=>e.symm ⟨t i,ht i⟩
  let b:=fun i=>e.symm ⟨s i,hs i⟩
  have ut (i) : u (a i)=t i:=by simp only [u,a,OrderIso.apply_symm_apply]
  have us (i) : u (b i)=s i:=by simp only [u,b,OrderIso.apply_symm_apply]
  have strict : StrictMono u:=fun i j lt=>e.strictMono lt
  have ao : Monotone a:=fun i j le=>e.symm.monotone (show t i≤t j from to₁ le)
  have bo : Monotone b:=fun i j le=>e.symm.monotone (show s i≤s j from so le)
  have bounds (j) : t 0≤u j ∧ u j≤t (Fin.last m):=by
    rcases Finset.mem_union.mp (e j).property with left|right
    · obtain ⟨i,_,val⟩:=Finset.mem_image.mp left
      exact ⟨(to₁ (Fin.zero_le i)).trans_eq val,val.symm.trans_le (to₁ (Fin.le_last i))⟩
    · obtain ⟨i,_,val⟩:=Finset.mem_image.mp right
      exact ⟨st.trans_le ((so (Fin.zero_le i)).trans_eq val),val.symm.trans_le ((so (Fin.le_last i)).trans_eq en.symm)⟩
  have first : a 0=0:=le_antisymm (strict.le_iff_le.mp ((ut _).trans_le (bounds 0).1)) (Fin.zero_le _)
  have last : a (Fin.last m)=Fin.last k:=le_antisymm (Fin.le_last _) (strict.le_iff_le.mp ((bounds _).2.trans_eq (ut _).symm))
  exact ⟨k,u,a,b,strict,ao,bo,first,(strict.injective ((us _).trans (st.symm.trans (ut _).symm))).trans first,
    last,(strict.injective ((us _).trans (en.symm.trans (ut _).symm))).trans last,ut,us⟩
end KS.Stability