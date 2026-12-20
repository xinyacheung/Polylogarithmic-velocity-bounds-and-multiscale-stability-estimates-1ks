import KS.Stability.DeepWings.ActualEncounterClock
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace KS.Stability

/-- A persistently strong actual edge captures the neighboring marker
within the time predicted by the gap. This is the consuming time estimate
after obtaining the genuine one-strong-end velocity sign. No positive
return of the clipped gap is possible during the strong interval. -/
theorem actual_deep_wing_strong_capture
    {a b W A : ℝ} (ab : a≤b) (Ap : 0<A) (D : ℝ → ℝ) (K : ℝ≥0)
    (lip : LipschitzWith K D) (order : ∀ t,0≤D t)
    (init : D a<W) (size : D a≤A*(b-a))
    (active : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      0<D t → D t<W → deriv D t≤-A) : D b=0 := by
  let Z := fun t => min (D t) W
  have zL : LipschitzWith K Z := lip.min_const _
  have ZD : ∀ t, D t<W → deriv Z t=deriv D t := by
    intro t H
    have eq : Z=ᶠ[𝓝 t] D := (lip.continuous.continuousAt.eventually_lt continuousAt_const H).mono
      (fun s hs => min_eq_left hs.le)
    exact eq.deriv_eq
  have zd : ∀ᵐ t ∂(volume.restrict (Ioc a b)),deriv Z t≤0 := by
    filter_upwards [active] with t act
    have H := order t
    by_cases hw : D t<W
    · rw [ZD t hw]
      by_cases h : 0<D t
      · exact (act h hw).trans (neg_nonpos.mpr Ap.le)
      · have zero : D t=0 := le_antisymm (not_lt.mp h) H
        have localMin : IsLocalMin D t := Eventually.of_forall (fun s => by rw [zero]; exact order s)
        rw [localMin.deriv_eq_zero]
    · have eqW : Z t=W := min_eq_right (not_lt.mp hw)
      have mx : IsLocalMax Z t := Eventually.of_forall (fun s => by rw [eqW]; exact min_le_right ..)
      rw [mx.deriv_eq_zero]
  have noRise (l r : ℝ) (aL : a≤l) (LR : l≤r) (rB : r≤b) : Z r≤Z l := by
    have h := ae_mono (Measure.restrict_mono (show Ioc l r⊆Ioc a b from Ioc_subset_Ioc aL rB) le_rfl) zd
    have AC : AbsolutelyContinuousOnInterval Z l r := zL.lipschitzOnWith.absolutelyContinuousOnInterval
    have v : (∫ t in l..r,deriv Z t)≤0 := by
      rw [intervalIntegral.integral_of_le LR]
      have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le LR).mp AC.intervalIntegrable_deriv
      simpa using integral_mono_ae i (integrable_zero _ _ _) h
    rw [AC.integral_deriv_eq_sub] at v
    exact sub_nonpos.mp v
  have small : ∀ t∈Icc a b,D t<W := by
    intro t ht
    have h := noRise a t le_rfl ht.1 ht.2
    have zA : Z a=D a := min_eq_left init.le
    rw [zA] at h
    exact lt_of_not_ge (fun q => (not_lt.mpr (min_eq_right q ▸ h)) init)
  by_contra ht
  have bp : 0<D b := lt_of_le_of_ne (order b) (Ne.symm ht)
  have dp (t : ℝ) (ht : t∈Icc a b) : 0<D t := by
    have H := noRise t b ht.1 ht.2 le_rfl
    change min (D b) W≤min (D t) W at H
    rw [min_eq_left (small b ⟨ab,le_rfl⟩).le,min_eq_left (small t ht).le] at H
    exact bp.trans_le H
  have Dfee : ∀ᵐ t ∂volume.restrict (Ioc a b),deriv D t≤-A := by
    filter_upwards [active,ae_restrict_mem measurableSet_Ioc] with t ac ht
    exact ac (dp t (Ioc_subset_Icc_self ht)) (small t (Ioc_subset_Icc_self ht))
  have Dac : AbsolutelyContinuousOnInterval D a b := lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have C : (∫ t in a..b,deriv D t)≤∫ _ in a..b,-A := by
    rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp
      Dac.intervalIntegrable_deriv) (integrable_const _) Dfee
  rw [Dac.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul] at C
  linarith only [C,size,bp]

end KS.Stability
