import KS.Stability.Flanks.ClusterWindows
open Set MeasureTheory
namespace KS.Stability

/-- Count actual restarts in a local finite label family. Each published
interval keeps every exterior gap open throughout and carries its own
true terminal isolation event. -/
theorem macro_flank_cluster_startup (A : Finset ℤ) (Z : ℤ→ℝ→ℝ)
    {T W ρ : ℝ} (tp : 0<T) (wp : 0<W) (rp : 0≤ρ) (spend : ρ*T≤W)
    (cont : ∀ i∈A,ContinuousOn (Z i) (Icc T (2*T)))
    (ord : ∀ t∈Icc T (2*T),∀ i∈A,∀ j∈A,i≤j → Z i t≤Z j t)
    (stick : ∀ s∈Icc T (2*T),∀ t∈Icc s (2*T),∀ i∈A,∀ j∈A,Z i s=Z j s → Z i t=Z j t)
    (bar : ∀ i∈A,∀ j∈A,∀ s∈Icc T (2*T),∀ t∈Icc s (2*T),
      |Z j s-Z i s|≤3*W → 4*W≤|Z j t-Z i t| → W≤(t-s)*(4*W/T+ρ)) :
    ∃ (F : Finset (ℤ×ℤ)) (I : {p // p∈F}→Finset ℕ) (l r : {p // p∈F}→ℕ→ℝ),
    (∑ p,(I p).card)≤12*A.card ∧
    (∀ p : {p // p∈F},p.val.1∈A ∧ p.val.2∈A ∧ ∀ i∈I p,T≤l p i ∧ l p i≤r p i ∧ r p i≤2*T ∧
      ∀ t∈Icc (l p i) (r p i),(∀ j∈A,Z j t=Z p.val.1 t ↔ j∈Icc p.val.1 p.val.2) ∧
        ∀ j∈A,j∉Icc p.val.1 p.val.2 → 3*W < |Z j t-Z p.val.1 t|) ∧
    (∀ p,∀ i∈I p,∀ j∈I p,i<j → r p i≤l p j) ∧
    ∀ t∈Icc T (2*T),∀ j∈A,(∀ k∈A,Z k t=Z j t ∨ 4*W≤|Z k t-Z j t|) →
      ∃ (p : {p // p∈F}) (i : ℕ),i∈I p ∧ t∈Icc (l p i) (r p i) ∧ Z p.val.1 t=Z j t := by
  classical
  obtain ⟨F,fc,extremes,cover⟩:=macro_flank_sticky_clusters A Z T (2*T) ord stick
  let P:={p // p∈F}
  have data (p : P):=macro_flank_cluster_windows A Z tp wp rp cont ord stick bar p.val
    (extremes _ p.property).1 (extremes _ p.property).2.1 (by
      obtain ⟨s,hs,eq,_⟩:=(extremes _ p.property).2.2.2
      exact ⟨s,hs,eq⟩)
  choose I l r cap cells order hit using data
  refine ⟨F,I,l,r,?_,?_,order,?_⟩
  · have scalar : 1+(2*T-T)*(4*W/T+ρ)/W≤6:=by
      rw [show (2*T-T)*(4*W/T+ρ)=4*W+ρ*T by field_simp;ring]
      have h:(4*W+ρ*T)/W≤5:=(div_le_iff₀ wp).mpr (by linarith only [spend])
      linarith only [h]
    have count (p : P) : (I p).card≤6:=by exact_mod_cast (cap p).trans scalar
    calc
      _ ≤ ∑ _p : P,6:=Finset.sum_le_sum (fun p _=>count p)
      _ = F.card*6:=by simp [P]
      _ ≤ _:=by omega
  · intro p
    refine ⟨(extremes p.val p.property).1,(extremes p.val p.property).2.1,?_⟩
    intro i hi
    obtain ⟨a,b,c,_,all⟩:=cells p i hi
    refine ⟨a,b,c,?_⟩
    intro t ht
    exact ⟨(all t ht).1,fun j hj outside=>(all t ht).2 j (Finset.mem_filter.mpr ⟨hj,outside⟩)⟩
  · intro t ht j hj isolated
    obtain ⟨p,hp,atj,group⟩:=cover t ht j hj
    let pp : P:=⟨p,hp⟩
    obtain ⟨pl,pr,lr,_⟩:=extremes p hp
    have same : Z p.1 t=Z p.2 t:=atj.trans (((group p.2 pr).mpr ⟨lr,le_rfl⟩).symm)
    have hot (k : ℤ) (hk : k∈A.filter (fun i=>i∉Icc p.1 p.2)) : 4*W≤|Z k t-Z p.1 t|:=by
      obtain ⟨mem,out⟩:=Finset.mem_filter.mp hk
      obtain e|d:=isolated k mem
      · exact False.elim (out ((group k mem).mp e))
      · rwa [atj]
    obtain ⟨i,hi,slice⟩:=hit pp t ht same hot
    exact ⟨pp,i,hi,slice,atj⟩
end KS.Stability
