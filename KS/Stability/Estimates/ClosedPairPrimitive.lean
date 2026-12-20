import KS.Stability.Estimates.InteriorToEndpointPair
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace KS.Stability

/-- A fixed weak pairing has a genuine closed-time primitive. Only its
strong/weak pairing traces at the two original ends are used. -/
theorem closed_pair_primitive {T : ℝ} (ht : 0≤T) (E H : ℝ → ℝ)
    (h0 : ContinuousWithinAt E (Ioi 0) 0) (hT : ContinuousAt E T)
    (hi : IntervalIntegrable H volume 0 T)
    (h : ∀ a b : ℝ,0<a → a≤b → b<T → E b-E a=∫ z in a..b,H z) :
    ∀ r∈Icc 0 T,E r-E 0=∫ z in 0..r,H z := by
  intro r hr
  rcases hr.2.eq_or_lt with he|hlt
  · subst r
    exact interior_to_endpoint_pair ht E H h0 hT hi h
  rcases hr.1.eq_or_lt with he|hpos
  · rw [← he,sub_self,intervalIntegral.integral_same]
  have : NeBot (𝓝[Ioo 0 r] 0) := left_nhdsWithin_Ioo_neBot hpos
  have hi' : IntervalIntegrable H volume 0 r :=
    hi.mono_set (by rw [uIcc_of_le hr.1,uIcc_of_le ht]; exact Icc_subset_Icc_right hr.2)
  have hi'' : IntegrableOn H (uIcc 0 r) volume := by
    rw [uIcc_of_le hr.1]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mp hi'
  have hc := continuousOn_primitive_interval_left hi''
  rw [uIcc_of_le hr.1] at hc
  have L := (hc 0 ⟨le_rfl,hr.1⟩).mono (show Ioo 0 r⊆Icc 0 r from Ioo_subset_Icc_self)
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := E r)).sub
    (h0.mono (show Ioo 0 r⊆Ioi 0 from fun _ hx => hx.1)))
  exact L.congr' (by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioo 0 r)] with a ha
    exact (h a r ha.1 ha.2.le hlt).symm)

end KS.Stability
