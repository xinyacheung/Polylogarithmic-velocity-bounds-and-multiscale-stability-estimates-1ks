import KS.Stability.Localization.InteractionActualBand
import KS.Stability.Localization.InteractionQuarticCore
import KS.Stability.Localization.InteractionQuarticSup
import KS.Stability.Localization.InteractionNaturalPrices
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Each band's shift supremum follows the time integral on the real
centered inner interval. The constants are independent of all scales and
data. D is the unweighted true bending integral and K includes B⁻¹. -/
theorem local_interaction_actual_corebands :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B D K : ℝ),
    a≤b → 1≤B → b-a≤B^(3/2:ℝ) → r^2*B^(3/4:ℝ)≤1 → 0≤D → 0≤K →
    (∀ t∈Icc a b,0<epoch+r^4*t) →
    ∀ (I : Finset ℤ) (bands : ℤ→Set ℝ),(∀ i,(bands i).Nonempty) →
    (∀ i∈I,∀ ℓ∈bands i,((Real.sqrt 2)^i)^2≤ℓ ∧ ℓ≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ ∧ ℓ≤B) →
    let U := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    let J := fun ℓ => (∫ t in a..b,∫ x in c-B/2..c+B/2,(U t (x+ℓ)-U t x)^4)/Real.sqrt ℓ
    (∀ t∈Icc a b,(∫ x in c-6*B..c+6*B,(U t x)^2)≤16) →
    (∫ t in a..b,∫ x in c-6*B..c+6*B,(deriv (deriv (U t)) x)^2)≤D →
    B⁻¹*(∫ t in a..b,∫ x in c-2*B..c+2*B,|U t x|^3)≤K →
    Real.sqrt (∑ i∈I,sSup ((fun ℓ => (J ℓ)^2) '' bands i))≤C*(1+D+K) := by
  obtain ⟨C,c1,band⟩ := local_interaction_actual_band
  have nc := zero_le_one.trans c1
  refine ⟨48*C,by linarith only [c1],?_⟩
  intro φ hφ p epoch x₀ r a b c B D K ab hb hT anti dp kp pos I bands ne inside U J mass diss cubic
  have bp := zero_lt_one.trans_le hb
  let ψ := fun x => finiteHLEnergyCutoff 0 ((x-c)/B)
  let W := fun ℓ => (∫ t in a..b,∫ x in c-B..c+B,ψ x*(U t (x+ℓ)-U t x)^4)/Real.sqrt ℓ
  have cψ : Continuous ψ := (finite_HL_energy_cutoff_cont 0).comp ((continuous_id.sub continuous_const).div_const _)
  have lh : c-B≤c+B := by linarith only [bp]
  have ih : c-B/2≤c+B/2 := by linarith only [bp]
  have test (ℓ : ℝ) : ContinuousOn (fun z : ℝ×ℝ => U z.1 (z.2+ℓ)) (Icc a b ×ˢ Icc (c-B) (c+B)) := by
    have H := (local_slow_shift_joint φ hφ (p:=p) (x₀:=x₀) (l:=c-B) (h:=c+B) (L:=1) zero_lt_one
      (fun t ht => by simpa only [one_mul] using pos t ht) ℓ).2 0 (by decide)
    simpa only [U,finiteProtectedHLSlowVelocity,one_mul,iteratedDeriv_zero] using H
  have ucont : ContinuousOn (fun z : ℝ×ℝ => U z.1 z.2) (Icc a b ×ˢ Icc (c-B) (c+B)) := by simpa only [add_zero] using test 0
  have small (i : ℤ) (hi : i∈I) (ℓ : ℝ) (hl : ℓ∈bands i) : J ℓ≤16*W ℓ := by
    have H := local_interaction_quartic_core ab (by linarith only [bp] : c-B≤c-B/2) ih
      (by linarith only [bp] : c+B/2≤c+B) (fun t x => U t (x+ℓ)-U t x) ψ ((test ℓ).sub ucont) cψ
      (fun x => finite_HL_energy_cutoff_nonneg _) (fun x hx => finite_HL_energy_cutoff_core
        ⟨(le_div_iff₀ bp).mpr (by linarith only [hx.1]),(div_le_iff₀ bp).mpr (by linarith only [hx.2])⟩)
    exact (div_le_div_of_nonneg_right H (Real.sqrt_nonneg _)).trans_eq (by dsimp only [W]; ring)
  have jp (ℓ : ℝ) : 0≤J ℓ := div_nonneg
    (intervalIntegral.integral_nonneg ab (fun t _ => intervalIntegral.integral_nonneg ih (fun x _ => by positivity))) (Real.sqrt_nonneg _)
  have residual := local_interaction_natural_prices hb hT (sq_nonneg r) anti
  have paid (f : ℤ→ℝ) (hf : ∀ i∈I,f i∈bands i) : (∑ i∈I,(W (f i))^2)≤(3*C*(1+D+K))^2 := by
    have H := band φ hφ p epoch x₀ r a b c B ab bp pos I f (fun i hi => inside i hi _ (hf i hi)) mass
    let V := ∫ t in a..b,∫ x in c-6*B..c+6*B,(deriv (deriv (U t)) x)^2
    let L := ∫ t in a..b,∫ x in c-2*B..c+2*B,|U t x|^3
    change (∑ i∈I,(W (f i))^2)≤(C*(1+V+(b-a)*((B⁻¹)^4+(r^2)^2)+B⁻¹*L))^2 at H
    change V≤D at diss
    change B⁻¹*L≤K at cubic
    apply H.trans
    have d0 : 0≤∫ t in a..b,∫ x in c-6*B..c+6*B,(deriv (deriv (U t)) x)^2 := intervalIntegral.integral_nonneg ab (fun _ _ =>
      intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => sq_nonneg _))
    have k0 : 0≤∫ t in a..b,∫ x in c-2*B..c+2*B,|U t x|^3 := intervalIntegral.integral_nonneg ab (fun _ _ =>
      intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => pow_nonneg (abs_nonneg _) _))
    have gap := sub_nonneg.mpr ab
    apply pow_le_pow_left₀ (by positivity)
    have num : 1+V+(b-a)*((B⁻¹)^4+(r^2)^2)+B⁻¹*L≤3*(1+D+K) := by linarith only [diss,cubic,residual,dp,kp]
    apply (mul_le_mul_of_nonneg_left num nc).trans_eq
    ring
  have H := local_interaction_quartic_sup I bands ne (fun _ => J) (fun _ => W) (fun _ _ x _ => jp x) small paid
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  exact H.trans_eq (by ring)
end KS.Stability