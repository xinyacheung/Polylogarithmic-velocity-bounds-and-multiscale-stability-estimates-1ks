import KS.Stability.DeepWings.ActualPhysicalMarkerOrder
import KS.Stability.DeepWings.ActualStrideCard
import KS.Stability.DeepWings.ActualSparseRightAdjacent
import KS.Stability.DeepWings.ActualEncounterUnion
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal
namespace KS.Stability

/-- A true strong mature center may have arbitrarily small neighboring
fibers. Charge only neighbors that are actual marks of the one fixed
coarse grid. Outside this measured set the same coarse grid certifies
isolation, even when original fine labels are arbitrarily close. -/
theorem actual_deep_wing_actual_coarse_nonisolation_clock (H : ℝ → ℝ → ℝ)
    {a b h T s t L W A ρ : ℝ} (hp : 0<h) (s0 : 0≤s) (st : s≤t) (tT : t≤T)
    (Lp : 0<L) (Wp : 0≤W) (Ap : 0<A) (rp : 0≤ρ)
    (hc : ∀ u∈Icc 0 T,ContinuousOn (H u) (Icc a b))
    (lowerIndex upperIndex : ℤ) (ilr : lowerIndex ≤ upperIndex) (I : Finset ℤ) (Idef : I=Finset.Icc lowerIndex upperIndex) (Z : ℤ → ℝ → ℝ) (K : ℤ→ℝ≥0) (m : ℕ) (mp : 0<m)
    (ac : ∀ i∈I,AbsolutelyContinuousOnInterval (Z i) 0 T)
    (vel : ∀ i∈I,actualFiniteMarkerVelocity H a b h T (Z i))
    (lip : ∀ i∈I,LipschitzWith (K i) (Z i))
    (initial : MonotoneOn (fun i => Z i 0) (I : Set ℤ))
    (strong : ℝ → ℝ → Prop)
    (sm : ∀ i∈I,MeasurableSet {u : ℝ | strong u (Z i u)}) :
    let μ := (volume : Measure ℝ).restrict (Ioc s t)
    let D := fun i j u => Z j u-Z i u
    let fiber := fun u x => I.filter (fun i => Z i u=x)
    let R := I.filter (fun i=>i%(m:ℤ)=0)
    let bad := {u : ℝ | u∈Icc s t ∧ ∃ x : ℝ,
      strong u x ∧ m≤(fiber u x).card ∧ ∃ j∈R,0 < abs (Z j u-x) ∧ |Z j u-x|<W}
    (∀ i∈I,∀ j∈I,i≤j → ∀ᵐ u ∂μ,deriv (D i j) u≤D i j u/L+ρ) →
    (∀ i∈I,∀ j∈I,i≤j → ∀ᵐ u ∂μ,(strong u (Z i u) ∨ strong u (Z j u)) → 0<D i j u → D i j u<W →
      deriv (D i j) u≤-A) →
    ∃ cover : Set ℝ,MeasurableSet cover ∧ bad⊆cover ∧
      (m:ℝ)*(A*μ.real cover)≤((I.card:ℝ)+(m:ℝ)-1)*(W+(t-s)*(W/L+ρ)) := by
  classical
  intro μ D fiber R bad base active
  have μtop : μ univ≠∞ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let inst : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr μtop⟩
  have sub : R⊆I := Finset.filter_subset _ _
  have ordered (u : ℝ) (hu : u∈Icc s t) : MonotoneOn (fun i=>Z i u) (I:Set ℤ) := by
    intro i hi j hj le
    exact actual_deep_wing_physical_marker_order H hp le_rfl (s0.trans hu.1) (hu.2.trans tT)
      hc (Z i) (Z j) (ac i hi) (ac j hj) (vel i hi) (vel j hj) (initial hi hj le)
  have count : R.card*m≤I.card+(m-1) := by
    simpa only [R,Idef] using actual_deep_wing_stride_card mp ilr
  let N := deepWingSuccessor R
  let event := fun i => {u : ℝ | (strong u (Z i u) ∨ strong u (Z (N i) u)) ∧ 0<D i (N i) u ∧ D i (N i) u<W}
  have ni (i : ℤ) (hi : i∈R) := deepWingSuccessor_mem hi
  have bm (i : ℤ) (hi : i∈R) : MeasurableSet (event i) := by
    have d : Continuous (D i (N i)) := (lip (N i) (sub (ni i hi).1)).continuous.sub (lip i (sub hi)).continuous
    exact ((sm i (sub hi)).union (sm (N i) (sub (ni i hi).1))).inter ((isOpen_lt continuous_const d).measurableSet.inter
      (isOpen_lt d continuous_const).measurableSet)
  have pay := actual_deep_wing_encounter_union R st Lp Wp Ap rp Z (fun i => Z (N i)) K (fun i => K (N i))
    (fun i hi => lip i (sub hi)) (fun i hi => lip (N i) (sub (ni i hi).1))
    (fun i hi =>
      ⟨ordered s ⟨le_rfl,st⟩ (sub hi) (sub (ni i hi).1) (ni i hi).2,
       ordered t ⟨st,le_rfl⟩ (sub hi) (sub (ni i hi).1) (ni i hi).2⟩)
    event bm
    (fun i hi => base i (sub hi) (N i) (sub (ni i hi).1) (ni i hi).2)
    (fun i hi => (active i (sub hi) (N i) (sub (ni i hi).1) (ni i hi).2).mono
      (fun u strongBound h => ⟨h.2.2,strongBound h.1 h.2.1 h.2.2⟩))
  have cov : bad⊆⋃ i∈R,event i := by
    rintro u ⟨hu,x,hx,mx,j,hj,jn,near⟩
    have H := ordered u hu
    have Jsub : fiber u x⊆I := Finset.filter_subset _ _
    obtain ⟨i,hi,mi⟩ := actual_deep_wing_stride_hits_packet mp (fiber u x)
      (fun i hi j hj k ik kj => by
        obtain ⟨ii,ei⟩ := Finset.mem_filter.mp hi
        obtain ⟨ji,ej⟩ := Finset.mem_filter.mp hj
        have ki : k∈I := by
          rw [Idef] at ii ji ⊢
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ii).1.trans ik,kj.trans (Finset.mem_Icc.mp ji).2⟩
        exact Finset.mem_filter.mpr ⟨ki,le_antisymm ((H ki ji kj).trans_eq ej) (ei.symm.trans_le (H ii ki ik))⟩) mx
    have iR : i∈R := Finset.mem_filter.mpr ⟨Jsub hi,mi⟩
    have ex : Z i u=x := (Finset.mem_filter.mp hi).2
    have mon : MonotoneOn (fun i=>Z i u) (R:Set ℤ) := fun i hi j hj le => H (sub hi) (sub hj) le
    rcases lt_trichotomy x (Z j u) with up|eq|down
    · obtain ⟨k,hk,eq,Dp,Dw⟩ := actual_deep_wing_sparse_adjacent R (fun i=>Z i u) mon iR hj (by rwa [ex])
      have hit : strong u (Z k u) := by rwa [eq,ex]
      have hW : Z j u-Z i u<W := by rw [ex]; exact (le_abs_self _).trans_lt near
      exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,Or.inl hit,sub_pos.mpr Dp,lt_of_le_of_lt Dw hW⟩⟩
    · rw [←eq,sub_self,abs_zero] at jn
      exact (lt_irrefl _ jn).elim
    · obtain ⟨k,hk,eq,Dp,Dw⟩ := actual_deep_wing_sparse_right_adjacent R (fun i=>Z i u) mon hj iR (by rwa [ex])
      have hit : strong u (Z (N k) u) := by change strong u (Z (deepWingSuccessor R k) u); rwa [eq,ex]
      have hW : Z i u-Z j u<W := by rw [ex]; linarith only [neg_abs_le (Z j u-x),near]
      exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,Or.inr hit,sub_pos.mpr Dp,lt_of_le_of_lt Dw hW⟩⟩
  refine ⟨⋃ i∈R,event i,pay.1,cov,?_⟩
  have clock := pay.2
  have cast : (R.card:ℝ)*(m:ℝ)≤(I.card:ℝ)+(m:ℝ)-1 := by
    have H : ((R.card*m:ℕ):ℝ)≤((I.card+(m-1):ℕ):ℝ) := by exact_mod_cast count
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1≤m from mp),Nat.cast_one,add_sub_assoc] using H
  have sign : 0≤W+(t-s)*(W/L+ρ) := by positivity
  calc
    _ ≤ (m:ℝ)*((R.card:ℝ)*(W+(t-s)*(W/L+ρ))) :=
      mul_le_mul_of_nonneg_left clock (Nat.cast_nonneg _)
    _ = ((R.card:ℝ)*(m:ℝ))*(W+(t-s)*(W/L+ρ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cast sign


end KS.Stability
