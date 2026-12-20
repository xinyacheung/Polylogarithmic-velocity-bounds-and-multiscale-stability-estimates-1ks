import KS.Stability.Localization.InteractionParentBands
import KS.Stability.Localization.InteractionCubicActual
import KS.Stability.Localization.InteractionDyadicRepresentative
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Fixed physical orbit. For each receiver the same outer finite
space-time moments control its cubic, using a single actual band at
each right-shift length in the far averaging shell. -/
theorem local_interaction_parent_cubic :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B D K : ℝ),
    a≤b → 1≤B → b-a≤B^(3/2:ℝ) → r^2*(2*B)^(3/4:ℝ)≤1 → 0≤D → 0≤K →
    (∀ t∈Icc a b,0<epoch+r^4*t) →
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    (∀ t∈Icc a b,∀ z,|z-c|≤11*B → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ z,|z-c|≤11*B → (∫ t in a..b,∫ x in z-B..z+B,(deriv (deriv (u t)) x)^2)≤D) →
    (∀ z,|z-c|≤3*B → B⁻¹*(∫ t in a..b,∫ x in z-B..z+B,|u t x|^3)≤K) →
    B⁻¹*(∫ t in a..b,∫ x in c-B..c+B,|u t x|^3)≤12+4*Real.sqrt (C*(1+D+K)) := by
  obtain ⟨C,c1,band⟩ := local_interaction_parent_bands
  refine ⟨C,c1,?_⟩
  intro φ hφ p epoch x₀ r a b c B D K ab hb hist anti dp kp pos u mass diss cubic
  have bp := zero_lt_one.trans_le hb
  have nc := zero_le_one.trans c1
  let J := fun k => (∫ t in a..b,∫ x in c-B..c+B,(u t (x+k)-u t x)^4)/Real.sqrt k
  apply local_interaction_cubic_actual φ hφ p epoch x₀ r a b c B (C*(1+D+K)) ab bp (by positivity) hist pos
  · intro t ht z hz; apply mass t ht z
    apply abs_le.mpr; constructor <;> linarith only [hz.1,hz.2,bp]
  · intro k hk
    have kpos : 0<k := by linarith only [hk.1,bp]
    obtain ⟨i,lo,hi⟩ := local_dyadic_representative kpos
    have raw := band φ hφ p epoch x₀ r a b c B D K ab hb hist anti dp kp pos {i} (fun _ => {k})
      (fun _ => singleton_nonempty _) (fun j hj z hz => by
        obtain rfl := Finset.mem_singleton.mp hj
        obtain rfl := mem_singleton_iff.mp hz
        exact ⟨lo,hi,kpos,by linarith only [hk.2,bp]⟩) mass diss cubic
    have jp : 0≤J k := div_nonneg (intervalIntegral.integral_nonneg ab (fun t _ => intervalIntegral.integral_nonneg
      (by linarith only [bp]) (fun x _ => by positivity))) (Real.sqrt_nonneg _)
    change J k≤_
    simp only [Finset.sum_singleton,image_singleton,csSup_singleton] at raw
    change Real.sqrt ((J k)^2)≤_ at raw
    rwa [Real.sqrt_sq jp] at raw
end KS.Stability