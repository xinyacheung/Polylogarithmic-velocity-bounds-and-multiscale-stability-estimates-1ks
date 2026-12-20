import KS.Stability.Localization.InteractionDyadicRepresentative
open Set
namespace KS.Stability
/-- A simultaneous finite band bound contains every individual positive
displacement in the admissible range. -/
theorem local_interaction_positive_shift (J : ℝ→ℝ) {k L M : ℝ} (kp : 0<k) (kl : k≤L) (jp : 0≤J k)
    (bands : ∀ (I : Finset ℤ) (D : ℤ→Set ℝ),(∀ i,(D i).Nonempty) →
      (∀ i∈I,∀ z∈D i,((Real.sqrt 2)^i)^2≤z ∧ z≤2*((Real.sqrt 2)^i)^2 ∧ 0<z ∧ z≤L) →
      Real.sqrt (∑ i∈I,sSup ((fun z => (J z)^2) '' D i))≤M) : J k≤M := by
  obtain ⟨i,lo,hi⟩ := local_dyadic_representative kp
  have H := bands {i} (fun _ => {k}) (fun _ => singleton_nonempty _) (fun j hj z hz => by
    obtain rfl := Finset.mem_singleton.mp hj
    obtain rfl := mem_singleton_iff.mp hz
    exact ⟨lo,hi,kp,kl⟩)
  simpa only [Finset.sum_singleton,image_singleton,csSup_singleton,Real.sqrt_sq jp] using H
end KS.Stability