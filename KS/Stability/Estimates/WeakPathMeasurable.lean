import KS.Stability.Clamped.EllipticChain
open Set Filter MeasureTheory Metric
open scoped Topology
namespace KS.Stability

theorem measurable_of_weak_continuous {X H : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (w : X → H) (hw : ∀ q : H,Continuous (fun t => inner ℝ (w t) q)) : Measurable w := by
  have hm (x : H) : Measurable (fun t => dist (w t) x) := by
    apply measurable_of_Iic
    intro r
    by_cases hr : 0 ≤ r
    · have eqn : (fun t => dist (w t) x) ⁻¹' Iic r =
          ⋂ q : H,{t | inner ℝ (w t) q-inner ℝ x q ≤ r*‖q‖} := by
        ext t; simp only [mem_preimage,mem_Iic,mem_iInter,mem_ofPred_eq,dist_eq_norm]
        constructor
        · intro h q; rw [← inner_sub_left]
          exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
        · intro h
          have h' := h (w t-x)
          rw [← inner_sub_left,real_inner_self_eq_norm_sq] at h'
          by_cases h0 : 0 < ‖w t-x‖
          · exact (mul_le_mul_iff_left₀ h0).mp (by simpa only [sq] using h')
          · exact (le_of_not_gt h0).trans hr
      rw [eqn]
      exact (isClosed_iInter (fun q => isClosed_le ((hw q).sub continuous_const) continuous_const)).measurableSet
    · have eqn : (fun t => dist (w t) x) ⁻¹' Iic r=∅ := by
        ext t; simp only [mem_preimage,mem_Iic,notMem_empty,iff_false]; exact not_le.mpr ((lt_of_not_ge hr).trans_le dist_nonneg)
      rw [eqn]; exact MeasurableSet.empty
  apply measurable_of_isOpen
  intro S hS
  choose r hr sub using fun x : S => Metric.isOpen_iff.mp hS x.val x.property
  obtain ⟨Q,hQ,hcover⟩ := (IsLindelof.of_coe (s := S)).elim_countable_subcover (fun q : S => ball q.val (r q))
    (fun _ => isOpen_ball) (by intro x hx; exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  have he : S=⋃ q ∈ Q,ball q.val (r q) := le_antisymm hcover (iUnion₂_subset fun q _ => sub q)
  rw [he]; simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hQ (fun q _ => (hm q.val) measurableSet_Iio)

end KS.Stability
