import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
open Set
namespace KS.Stability

/-- Linear count of all distinct endpoint pairs of a nested or disjoint
family of label blocks. Labels may have arbitrary gaps. -/
theorem macro_flank_cluster_count (A : Finset ℤ) (F : Finset (ℤ×ℤ))
    (ends : ∀ p∈F,p.1∈A ∧ p.2∈A ∧ p.1≤p.2)
    (nest : ∀ p∈F,∀ q∈F,p.2<q.1 ∨ q.2<p.1 ∨
      (p.1≤q.1 ∧ q.2≤p.2) ∨ (q.1≤p.1 ∧ p.2≤q.2)) :
    F.card≤2*A.card := by
  classical
  let candidates (p : ℤ×ℤ):=insert p.1 ((F.filter (fun q=>p.1=q.1 ∧ q.2<p.2)).image Prod.snd)
  have ne (p : ℤ×ℤ) : (candidates p).Nonempty:=⟨p.1,Finset.mem_insert_self ..⟩
  let cut (p : ℤ×ℤ):=(candidates p).max' (ne p)
  have lower (p : ℤ×ℤ) : p.1≤cut p:=(candidates p).le_max' _ (Finset.mem_insert_self ..)
  have attained (p : ℤ×ℤ) : cut p=p.1 ∨ ∃ q∈F,p.1=q.1 ∧ q.2<p.2 ∧ q.2=cut p:=by
    obtain h|h:=Finset.mem_insert.mp ((candidates p).max'_mem (ne p))
    · exact Or.inl h
    · obtain ⟨q,hq,eq⟩:=Finset.mem_image.mp h
      exact Or.inr ⟨q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2.1,(Finset.mem_filter.mp hq).2.2,eq⟩
  have upper (p : ℤ×ℤ) (non : p.1<p.2) : cut p<p.2:=by
    obtain e|⟨q,hq,a,b,c⟩:=attained p <;> omega
  have inA (p : ℤ×ℤ) (hp : p∈F) : cut p∈A:=by
    obtain e|⟨q,hq,a,b,c⟩:=attained p
    · rw [e];exact (ends p hp).1
    · rw [←c];exact (ends q hq).2.1
  have separate (p q : ℤ×ℤ) (hp : p∈F) (hq : q∈F)
      (pn : p.1<p.2) (qn : q.1<q.2) (ord : p.1≤q.1) (eq : cut p=cut q) : p=q:=by
    have lp:=lower p
    have lq:=lower q
    have up:=upper p pn
    have uq:=upper q qn
    by_cases same : p.1=q.1
    · have cmp (i j : ℤ×ℤ) (hi : i∈F) (hij : j.1=i.1) (small : i.2<j.2) : i.2≤cut j:=
        (candidates j).le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i,Finset.mem_filter.mpr ⟨hi,hij,small⟩,rfl⟩))
      apply Prod.ext same
      rcases lt_trichotomy p.2 q.2 with h|h|h
      · have tmp:=cmp p q hp same.symm h;omega
      · exact h
      · have tmp:=cmp q p hq same h;omega
    · obtain e|⟨z,hz,left,sm,right⟩:=attained p
      · omega
      · rcases nest z hz q hq with h|h|⟨h,h'⟩|⟨h,h'⟩ <;> omega
  let enc (p : ℤ×ℤ) : Bool×ℤ:=(decide (p.1=p.2),if p.1=p.2 then p.1 else cut p)
  have bound:=Finset.card_le_card_of_injOn (s:=F) (t:=(Finset.univ : Finset Bool) ×ˢ A) enc (by
    intro p hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change (if p.1=p.2 then p.1 else cut p)∈A
    split <;> first | exact (ends p hp).1 | exact inA p hp) (by
    intro p hp q hq eq
    have f:=congrArg Prod.fst eq
    have g:=congrArg Prod.snd eq
    by_cases ep : p.1=p.2 <;> by_cases eq' : q.1=q.2 <;> simp only [enc,ep,eq',ite_true,ite_false,decide_true,decide_false] at f g
    · exact Prod.ext (ep.trans (g.trans eq'.symm)) g
    · contradiction
    · contradiction
    · have pn:=lt_of_le_of_ne (ends p hp).2.2 ep
      have qn:=lt_of_le_of_ne (ends q hq).2.2 eq'
      rcases le_total p.1 q.1 with h|h
      · exact separate p q hp hq pn qn h g
      · exact (separate q p hq hp qn pn h g.symm).symm)
  simpa using bound
end KS.Stability
