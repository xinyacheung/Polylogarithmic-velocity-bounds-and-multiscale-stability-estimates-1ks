import KS.Stability.Flanks.ClusterBirth
import KS.Stability.Flanks.FamilyIsolationCover
open Set MeasureTheory
namespace KS.Stability

/-- For an actually occurring pair of outer labels, start its clock only
at its true first coalescence. Every retained segment has precisely this
cluster throughout, and every exterior marker stays at distance > W. -/
theorem macro_flank_cluster_windows (A : Finset ℤ) (Z : ℤ→ℝ→ℝ)
    {a b L W ρ : ℝ} (lp : 0<L) (wp : 0<W) (rp : 0≤ρ)
    (cont : ∀ i∈A,ContinuousOn (Z i) (Icc a b))
    (ord : ∀ t∈Icc a b,∀ i∈A,∀ j∈A,i≤j → Z i t≤Z j t)
    (stick : ∀ s∈Icc a b,∀ t∈Icc s b,∀ i∈A,∀ j∈A,Z i s=Z j s → Z i t=Z j t)
    (bar : ∀ i∈A,∀ j∈A,∀ s∈Icc a b,∀ t∈Icc s b,
      |Z j s-Z i s|≤3*W → 4*W≤|Z j t-Z i t| → W≤(t-s)*(4*W/L+ρ))
    (p : ℤ×ℤ) (pl : p.1∈A) (pr : p.2∈A) (meet : ∃ t∈Icc a b,Z p.1 t=Z p.2 t) :
    let out:=A.filter fun i=>i∉Icc p.1 p.2
    ∃ (I : Finset ℕ) (l r : ℕ→ℝ),
    (I.card:ℝ)≤1+(b-a)*(4*W/L+ρ)/W ∧
    (∀ i∈I,a≤l i ∧ l i≤r i ∧ r i≤b ∧
      (∀ j∈out,4*W≤|Z j (r i)-Z p.1 (r i)|) ∧
      ∀ t∈Icc (l i) (r i),(∀ j∈A,Z j t=Z p.1 t ↔ j∈Icc p.1 p.2) ∧
        ∀ j∈out,3*W < |Z j t-Z p.1 t|) ∧
    (∀ i∈I,∀ j∈I,i<j → r i≤l j) ∧
    (∀ t∈Icc a b,Z p.1 t=Z p.2 t → (∀ j∈out,4*W≤|Z j t-Z p.1 t|) →
      ∃ i∈I,t∈Icc (l i) (r i)) := by
  intro out
  obtain ⟨c,hc,joined⟩:=macro_flank_cluster_birth (Z p.1) (Z p.2)
    (cont _ pl) (cont _ pr) meet (fun s hs t ht=>stick s hs t ht _ pl _ pr)
  let D:=fun j t=>|Z j t-Z p.1 t|-2*W
  have sub : Icc c b⊆Icc a b:=Icc_subset_Icc_left hc.1
  have offset : 0≤ρ+2*W/L:=by positivity
  have cell:=macro_flank_family_isolation_cover out hc.2 lp wp offset D
    (fun j hj=>(((cont _ (Finset.mem_filter.mp hj).1).sub (cont _ pl)).abs.sub continuousOn_const).mono sub)
    (by
      intro j hj s hs t ht low high
      change |Z j s-Z p.1 s|-2*W≤W at low
      change 2*W≤|Z j t-Z p.1 t|-2*W at high
      have g:=bar _ pl _ (Finset.mem_filter.mp hj).1 s (sub hs) t ht (by linarith only [low]) (by linarith only [high])
      convert g using 1; ring)
  obtain ⟨I,l,r,cap,local',ord',cov⟩:=cell
  rw [show 2*W/L+(ρ+2*W/L)=4*W/L+ρ by ring] at cap
  have P0 : 0≤4*W/L+ρ:=by positivity
  refine ⟨I,l,r,cap.trans (add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hc.1 b) P0) wp.le) _),?_,ord',?_⟩
  · intro i hi
    obtain ⟨cl,lr,rb,hot,stay⟩:=local' i hi
    refine ⟨hc.1.trans cl,lr,rb,fun j hj=>by have H:=hot j hj;dsimp only [D] at H;linarith only [H],?_⟩
    intro t ht
    have mem : t∈Icc a b:=⟨hc.1.trans (cl.trans ht.1),ht.2.trans rb⟩
    have eq:=(joined t mem).mpr (cl.trans ht.1)
    refine ⟨?_,fun j hj=>by have H:=stay t ht j hj;dsimp only [D] at H;linarith only [H]⟩
    intro j hj
    constructor
    · intro same
      by_contra outside
      have hh:=stay t ht j (Finset.mem_filter.mpr ⟨hj,outside⟩)
      change W < |Z j t-Z p.1 t|-2*W at hh
      rw [same,sub_self,abs_zero] at hh
      linarith only [hh,wp]
    · intro h
      exact le_antisymm ((ord _ mem _ hj _ pr h.2).trans_eq eq.symm) (ord _ mem _ pl _ hj h.1)
  · intro t ht eq high
    exact cov t ⟨(joined t ht).mp eq,ht.2⟩ (fun j hj=>by have H:=high j hj;dsimp only [D];linarith only [H])
end KS.Stability
