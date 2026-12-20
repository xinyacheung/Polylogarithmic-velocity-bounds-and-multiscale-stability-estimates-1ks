import KS.Stability.Estimates.MaterialWindowOverlap
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJetCoefficients

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace KS.Stability

/-- All four weak-jet coefficients agree at every common time of
two windows, including their two traces. -/
theorem physicalWeakJetCoefficients_eq_on_overlap
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {a b c d t : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (ht : t ∈ Icc a b) (ht' : t ∈ Icc c d) (h θ x : ℝ) :
    let F := physicalWeakJetCoefficients φ hφ h θ hab
    let G := physicalWeakJetCoefficients φ hφ h θ hcd
    F.1 (t,x) = G.1 (t,x) ∧ F.2.1 (t,x) = G.2.1 (t,x) ∧
      F.2.2.1 (t,x) = G.2.2.1 (t,x) ∧ F.2.2.2 (t,x) = G.2.2.2 (t,x) := by
  obtain ⟨he,hg⟩ := material_window_overlap φ hφ hab hcd ht ht' h x
  simp only [physicalWeakJetCoefficients, Function.uncurry, clampedPhysicalKSHeightGap,
    projIcc_of_mem hab ht, projIcc_of_mem hcd ht', he, hg, and_self]

/-- Positive elapsed subslabs exhaust the initial-time slab without
assigning a classical second trace at elapsed time zero. -/
theorem positive_elapsed_product_exhaustion {s c : ℝ} {a : ℕ → ℝ}
    (ha : ∀ n, s ≤ a n) (ha' : Antitone a) (ha₀ : Tendsto a atTop (𝓝 s)) :
    let μ := ((volume : Measure ℝ).restrict (Ioc s c)).prod (volume : Measure ℝ)
    let S := fun n => Ioc (a n) c ×ˢ (univ : Set ℝ)
    (∀ n, MeasurableSet (S n)) ∧ Monotone S ∧
      (∀ᵐ p ∂μ, ∃ n, p ∈ S n) ∧
      ∀ n, μ.restrict (S n) = ((volume : Measure ℝ).restrict (Ioc (a n) c)).prod volume := by
  dsimp only
  let μ := ((volume : Measure ℝ).restrict (Ioc s c)).prod (volume : Measure ℝ)
  let S := fun n => Ioc (a n) c ×ˢ (univ : Set ℝ)
  have hsub (n : ℕ) : Ioc (a n) c ⊆ Ioc s c :=
    fun _ ht => ⟨(ha n).trans_lt ht.1,ht.2⟩
  refine ⟨fun _ => measurableSet_Ioc.prod MeasurableSet.univ, ?_, ?_, ?_⟩
  · intro i j hij p hp
    exact ⟨⟨(ha' hij).trans_lt hp.1.1,hp.1.2⟩,hp.2⟩
  · change ∀ᵐ p ∂μ, ∃ n, p ∈ S n
    rw [show μ = ((volume : Measure (ℝ × ℝ)).restrict (Ioc s c ×ˢ (univ : Set ℝ))) by
      simpa only [μ,Measure.volume_eq_prod] using
        (Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (Ioc s c))]
    rw [ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine Eventually.of_forall fun p hp => ?_
    have ht : ∀ᶠ n in atTop, a n < p.1 := ha₀ (gt_mem_nhds hp.1.1)
    obtain ⟨n,hn⟩ := ht.exists
    exact ⟨n,⟨⟨hn,hp.1.2⟩,hp.2⟩⟩
  · intro n
    change μ.restrict (S n) = _
    simp only [μ,S,Measure.restrict_prod_eq_prod_univ]
    rw [Measure.restrict_restrict_of_subset (Set.prod_mono (hsub n) Subset.rfl)]


end KS.Stability