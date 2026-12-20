import KS.Stability.Flanks.IsolationCover
open Set Filter MeasureTheory
namespace KS.Stability

/-- All exterior gaps use one time mesh per cluster. No factor for the
number of competitors enters the startup count. Gaps need only be
continuous on the actual cluster lifetime. -/
theorem macro_flank_family_isolation_cover {ι : Type*} (A : Finset ι)
    {a b L W ρ : ℝ} (ab : a≤b) (lp : 0<L) (wp : 0<W) (rp : 0≤ρ)
    (D : ι→ℝ→ℝ) (cont : ∀ i∈A,ContinuousOn (D i) (Icc a b))
    (crossing : ∀ i∈A,∀ s∈Icc a b,∀ t∈Icc s b,D i s≤W → 2*W≤D i t → W≤(t-s)*(2*W/L+ρ)) :
    ∃ (I : Finset ℕ) (l r : ℕ→ℝ),
    (I.card:ℝ)≤1+(b-a)*(2*W/L+ρ)/W ∧
    (∀ i∈I,a≤l i ∧ l i≤r i ∧ r i≤b ∧
      (∀ j∈A,2*W≤D j (r i)) ∧ ∀ t∈Icc (l i) (r i),∀ j∈A,W<D j t) ∧
    (∀ i∈I,∀ j∈I,i<j → r i≤l j) ∧
    (∀ t∈Icc a b,(∀ j∈A,2*W≤D j t) → ∃ i∈I,t∈Icc (l i) (r i)) := by
  classical
  by_cases ne : A.Nonempty
  · let clip:=fun t : ℝ=>max a (min t b)
    have cc : Continuous clip:=continuous_const.max (continuous_id.min continuous_const)
    have ch (t : ℝ) : clip t∈Icc a b:=⟨le_max_left ..,max_le ab (min_le_right ..)⟩
    have same {t : ℝ} (h : t∈Icc a b) : clip t=t:=by dsimp only [clip];rw [min_eq_left h.2,max_eq_right h.1]
    let d:=fun t=>A.inf' ne (fun i=>D i (clip t))
    have dc : Continuous d:=Continuous.finset_inf'_apply ne (fun j hj=>(cont j hj).comp_continuous cc ch)
    have high {t v : ℝ} (h : t∈Icc a b) : v≤d t ↔ ∀ i∈A,v≤D i t:=by
      dsimp only [d];rw [same h,Finset.le_inf'_iff]
    have bar (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc s b) (small : d s≤W) (big : 2*W≤d t) :
        W≤(t-s)*(2*W/L+ρ):=by
      obtain ⟨i,hi,lo⟩:=(Finset.inf'_le_iff ne).mp small
      rw [same hs] at lo
      exact crossing i hi s hs t ht lo ((high ⟨hs.1.trans ht.1,ht.2⟩).mp big i hi)
    obtain ⟨I,l,r,cap,cell,order,cov⟩:=macro_flank_gap_cover ab lp wp rp d dc bar
    refine ⟨I,l,r,cap,?_,order,fun t ht hh=>cov t ht ((high ht).mpr hh)⟩
    intro i hi
    obtain ⟨al,lr,rb,hot,all⟩:=cell i hi
    refine ⟨al,lr,rb,(high ⟨al.trans lr,rb⟩).mp hot,?_⟩
    intro t ht j hj
    exact (all t ht).trans_le ((high ⟨al.trans ht.1,ht.2.trans rb⟩).mp le_rfl j hj)
  · have empty:=Finset.not_nonempty_iff_eq_empty.mp ne
    subst A
    refine ⟨{0},fun _=>a,fun _=>b,?_,?_,?_,?_⟩
    · simp only [Finset.card_singleton,Nat.cast_one,le_add_iff_nonneg_right]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr ab) (by positivity)) wp.le
    · simp [ab]
    · simp
    · intro t ht _;exact ⟨0,Finset.mem_singleton_self _,ht⟩
end KS.Stability
