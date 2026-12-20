import KS.Stability.Flanks.ClusterCount
import KS.Stability.Flanks.IsolationCover
open Set
namespace KS.Stability

/-- Actual outer label pairs attained at any time of an ordered sticky
evolution. The finite family covers every instantaneous fibre. -/
theorem macro_flank_sticky_clusters (A : Finset ℤ) (Z : ℤ→ℝ→ℝ) (a b : ℝ)
    (ord : ∀ t∈Icc a b,∀ i∈A,∀ j∈A,i ≤ j → Z i t ≤ Z j t)
    (stick : ∀ s∈Icc a b,∀ t∈Icc s b,∀ i∈A,∀ j∈A,Z i s=Z j s → Z i t=Z j t) :
    ∃ F : Finset (ℤ×ℤ),F.card ≤ 2*A.card ∧
      (∀ p∈F,p.1∈A ∧ p.2∈A ∧ p.1 ≤ p.2 ∧
        ∃ t∈Icc a b,Z p.1 t=Z p.2 t ∧ ∀ i∈A,Z i t=Z p.1 t → p.1 ≤ i ∧ i ≤ p.2) ∧
      ∀ t∈Icc a b,∀ i∈A,∃ p∈F,Z p.1 t=Z i t ∧
        ∀ j∈A,Z j t=Z i t ↔ p.1 ≤ j ∧ j ≤ p.2 := by
  classical
  let data (p : ℤ×ℤ):=p.1 ≤ p.2 ∧ ∃ t∈Icc a b,Z p.1 t=Z p.2 t ∧
    ∀ i∈A,Z i t=Z p.1 t → p.1 ≤ i ∧ i ≤ p.2
  let F:=(A.product A).filter data
  have info (p : ℤ×ℤ) (hp : p∈F) : p.1∈A ∧ p.2∈A ∧ data p:=by
    obtain ⟨pq,d⟩:=Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_product.mp pq).1,(Finset.mem_product.mp pq).2,d⟩
  have inside {t : ℝ} (ht : t∈Icc a b) {l r j : ℤ} (hl : l∈A) (hr : r∈A)
      (hj : j∈A) (lj : l ≤ j) (jr : j ≤ r) (eq : Z l t=Z r t) : Z j t=Z l t:=
    le_antisymm ((ord t ht j hj r hr jr).trans_eq eq.symm) (ord t ht l hl j hj lj)
  have joined (p q : ℤ×ℤ) (hp : p∈F) (hq : q∈F) (j : ℤ) (hj : j∈A)
      (pj : p.1 ≤ j ∧ j ≤ p.2) (qj : q.1 ≤ j ∧ j ≤ q.2) :
      (p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2):=by
    obtain ⟨pl,pr,_,t,ht,ep,cp⟩:=info p hp
    obtain ⟨ql,qr,_,s,hs,eq,cq⟩:=info q hq
    have pt:=inside ht pl pr hj pj.1 pj.2 ep
    have qs:=inside hs ql qr hj qj.1 qj.2 eq
    rcases le_total t s with ts|st
    · have h₁:=stick t ht s ⟨ts,hs.2⟩ p.1 pl j hj pt.symm
      have h₂:=stick t ht s ⟨ts,hs.2⟩ p.2 pr j hj (ep.symm.trans pt.symm)
      exact Or.inr ⟨(cq _ pl (h₁.trans qs)).1,(cq _ pr (h₂.trans qs)).2⟩
    · have h₁:=stick s hs t ⟨st,ht.2⟩ q.1 ql j hj qs.symm
      have h₂:=stick s hs t ⟨st,ht.2⟩ q.2 qr j hj (eq.symm.trans qs.symm)
      exact Or.inl ⟨(cp _ ql (h₁.trans pt)).1,(cp _ qr (h₂.trans pt)).2⟩
  refine ⟨F,macro_flank_cluster_count A F (fun p hp=>⟨(info p hp).1,(info p hp).2.1,(info p hp).2.2.1⟩) ?_,info,?_⟩
  · intro p hp q hq
    by_cases sep : p.2<q.1
    · exact Or.inl sep
    by_cases sep' : q.2<p.1
    · exact Or.inr (Or.inl sep')
    right;right
    rcases le_total p.1 q.1 with h|h
    · exact joined p q hp hq q.1 (info q hq).1 ⟨h,not_lt.mp sep⟩ ⟨le_rfl,(info q hq).2.2.1⟩
    · exact joined p q hp hq p.1 (info p hp).1 ⟨le_rfl,(info p hp).2.2.1⟩ ⟨h,not_lt.mp sep'⟩
  · intro t ht i hi
    let B:=A.filter fun j=>Z j t=Z i t
    have h : B.Nonempty:=⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    let l:=B.min' h
    let r:=B.max' h
    have lm:=Finset.mem_filter.mp (B.min'_mem h)
    have rm:=Finset.mem_filter.mp (B.max'_mem h)
    change l∈A ∧ Z l t=Z i t at lm
    change r∈A ∧ Z r t=Z i t at rm
    have ev := lm.2.trans rm.2.symm
    have ch (j : ℤ) (hj : j∈A) (v : Z j t=Z i t) : l ≤ j ∧ j ≤ r:=
      ⟨B.min'_le _ (Finset.mem_filter.mpr ⟨hj,v⟩),B.le_max' _ (Finset.mem_filter.mpr ⟨hj,v⟩)⟩
    have pq : (l,r)∈F:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨lm.1,rm.1⟩,
      (B.min'_le_max' h),t,ht,ev,fun j hj e=>ch j hj (e.trans lm.2)⟩
    exact ⟨(l,r),pq,lm.2,fun j hj=>⟨ch j hj,fun h=>(inside ht lm.1 rm.1 hj h.1 h.2 ev).trans lm.2⟩⟩
end KS.Stability
