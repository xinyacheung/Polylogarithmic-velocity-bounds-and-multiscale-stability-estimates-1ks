import KS.Stability.DeepWings.ActualIsolationReturn
open Set Filter MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- Last high point of each short physical time cell. Only the interval up
to this point is used, so an upper bound on the derivative suffices. -/
theorem macro_flank_gap_cover {a b L W ρ : ℝ} (ab : a≤b) (lp : 0<L)
    (wp : 0<W) (rp : 0≤ρ) (D : ℝ→ℝ) (cont : Continuous D)
    (barrier : ∀ s∈Icc a b,∀ t∈Icc s b,D s≤W → 2*W≤D t → W≤(t-s)*(2*W/L+ρ)) :
    ∃ (I : Finset ℕ) (l r : ℕ→ℝ),
    (I.card:ℝ)≤1+(b-a)*(2*W/L+ρ)/W ∧
    (∀ i∈I,a≤l i ∧ l i≤r i ∧ r i≤b ∧ 2*W≤D (r i) ∧ ∀ t∈Icc (l i) (r i),W<D t) ∧
    (∀ i∈I,∀ j∈I,i<j → r i≤l j) ∧
    (∀ t∈Icc a b,2*W≤D t → ∃ i∈I,t∈Icc (l i) (r i)) := by
  classical
  let P:=2*W/L+ρ
  have pp : 0<P:=by dsimp only [P];positivity
  let v:=(b-a)*P/W
  have v0 : 0≤v:=div_nonneg (mul_nonneg (sub_nonneg.mpr ab) pp.le) wp.le
  let N:=⌊v⌋₊+1
  have Np : 0<N:=Nat.succ_pos _
  have Npos : 0<(N:ℝ):=by exact_mod_cast Np
  have nv : v<(N:ℝ):=by simpa only [N,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one v
  have vn : (N:ℝ)≤1+v:=by dsimp only [N];push_cast;linarith only [Nat.floor_le v0]
  let h:=(b-a)/(N:ℝ)
  have h0 : 0≤h:=div_nonneg (sub_nonneg.mpr ab) Npos.le
  have loss : h*P<W:=by
    have H:=(div_lt_iff₀ wp).mp nv
    dsimp only [h];rw [div_mul_eq_mul_div,div_lt_iff₀ Npos];linarith only [H]
  let q:=fun i : ℕ=>a+(i:ℝ)*h
  have monoQ : Monotone q:=fun i j ij=>add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ij : (i:ℝ)≤j) h0) _
  have qa : q 0=a:=by simp [q]
  have qb : q N=b:=by dsimp only [q,h];field_simp;ring
  have step (i : ℕ) : q (i+1)-q i=h:=by simp only [q,Nat.cast_add,Nat.cast_one];ring
  let A:=fun i=>Icc (q i) (q (i+1)) ∩ (D ⁻¹' Ici (2*W))
  let I:=(Finset.range N).filter fun i=>(A i).Nonempty
  have compact (i : ℕ) : IsCompact (A i):=isCompact_Icc.inter_right (isClosed_Ici.preimage cont)
  let r:=fun i=>sSup (A i)
  have peak (i : ℕ) (hi : i∈I) : IsGreatest (A i) (r i):=by
    obtain ⟨x,hx⟩:=(compact i).exists_isGreatest (Finset.mem_filter.mp hi).2
    change IsGreatest (A i) (sSup (A i))
    rwa [hx.csSup_eq]
  have ix (i : ℕ) (hi : i∈I) : i<N:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have limits (i : ℕ) (hi : i∈I) : a≤q i ∧ r i≤b:=by
    rw [←qa,←qb];exact ⟨monoQ (Nat.zero_le _),(peak i hi).1.1.2.trans (monoQ (ix i hi))⟩
  have cov (i : ℕ) : ∀ t∈Icc (q 0) (q i),0 < i → ∃ j < i,t∈Icc (q j) (q (j+1)):=by
    induction i with
    | zero => intro t ht pos;omega
    | succ i ih =>
      intro t ht _
      by_cases ct : q i≤t
      · exact ⟨i,Nat.lt_succ_self _,ct,ht.2⟩
      · have ip : 0 < i:=by
          by_contra! hz
          have e : i=0:=by omega
          subst i
          exact ct ht.1
        obtain ⟨j,hj,H⟩:=ih t ⟨ht.1,(not_le.mp ct).le⟩ ip
        exact ⟨j,Nat.lt_trans hj (Nat.lt_succ_self _),H⟩
  refine ⟨I,q,r,?_,?_,?_,?_⟩
  · have H : I.card≤N:=(Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    exact (show (I.card:ℝ)≤N by exact_mod_cast H).trans vn
  · intro i hi
    have ix:=limits i hi
    have pk:=(peak i hi).1
    refine ⟨ix.1,pk.1.1,ix.2,pk.2,?_⟩
    intro t ht
    by_contra! low
    have paid:=barrier t ⟨ix.1.trans ht.1,ht.2.trans ix.2⟩ (r i) ⟨ht.2,ix.2⟩ low pk.2
    have len : r i-t≤h:=by linarith only [pk.1.2,ht.1,step i]
    exact (not_lt_of_ge paid) ((mul_le_mul_of_nonneg_right len pp.le).trans_lt loss)
  · intro i hi j hj ij
    exact (peak i hi).1.1.2.trans (monoQ ij)
  · intro t ht top
    obtain ⟨i,hi,cell⟩:=cov N t (by rwa [qa,qb]) Np
    have mem : t∈A i:=⟨cell,top⟩
    have ok : i∈I:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,⟨t,mem⟩⟩
    exact ⟨i,ok,cell.1,(peak i ok).2 mem⟩

theorem macro_flank_isolation_cover {a b L W ρ : ℝ} (ab : a≤b) (lp : 0<L)
    (wp : 0<W) (rp : 0≤ρ) (D : ℝ→ℝ) (K : ℝ≥0) (lip : LipschitzWith K D)
    (base : ∀ᵐ τ ∂(volume.restrict (Ioc a b)),deriv D τ≤D τ/L+ρ) :
    ∃ (I : Finset ℕ) (l r : ℕ→ℝ),
    (I.card:ℝ)≤1+(b-a)*(2*W/L+ρ)/W ∧
    (∀ i∈I,a≤l i ∧ l i≤r i ∧ r i≤b ∧ 2*W≤D (r i) ∧ ∀ t∈Icc (l i) (r i),W<D t) ∧
    (∀ i∈I,∀ j∈I,i<j → r i≤l j) ∧
    (∀ t∈Icc a b,2*W≤D t → ∃ i∈I,t∈Icc (l i) (r i)) := by
  apply macro_flank_gap_cover ab lp wp rp D lip.continuous
  intro s hs t ht low high
  exact actual_deep_wing_isolation_return ht.1 lp wp rp D K lip low high
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hs.1 ht.2) le_rfl) base)
end KS.Stability
