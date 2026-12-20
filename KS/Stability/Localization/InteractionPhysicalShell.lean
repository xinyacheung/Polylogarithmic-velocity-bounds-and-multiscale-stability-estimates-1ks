import KS.Stability.Localization.InteractionParentCubic
import KS.Stability.Localization.DissipationParent
import KS.Stability.Localization.InteractionShellAbsorb
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Fixed true parent centers. Only the radius-B square masses are
needed to propagate the same genuine space-time budget eleven radii
inward, with no change of the time interval. -/
theorem local_interaction_physical_shell :
    ∃ α P : ℝ,0<α ∧ 1≤P ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B H : ℝ),
    a≤b → 1≤B → b-a≤B^(3/2:ℝ) → r^2*(2*B)^(3/4:ℝ)≤1 → 0≤H →
    (∀ t∈Icc a b,0<epoch+r^4*t) →
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    let d := fun z => ∫ t in a..b,∫ x in z-B..z+B,(deriv (deriv (u t)) x)^2
    let k := fun z => B⁻¹*(∫ t in a..b,∫ x in z-B..z+B,|u t x|^3)
    let F := fun z => k z+α*d z
    (∀ t∈Icc a b,∀ z,|z-c|≤11*B → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ z,|z-c|≤11*B → F z≤H) → F c≤P+H/2 := by
  obtain ⟨A,a1,lower⟩ := local_dissipation_parent
  obtain ⟨C,c1,upper⟩ := local_interaction_parent_cubic
  obtain ⟨α,P,ap,p1,pay⟩ := local_interaction_shell_absorb a1 c1
  refine ⟨α,P,ap,p1,?_⟩
  intro φ hφ p epoch x₀ r a b c B H ab hb hist anti hp pos u d k F mass outer
  have bp := zero_lt_one.trans_le hb
  have dn (z : ℝ) : 0≤d z := intervalIntegral.integral_nonneg ab (fun t _ => intervalIntegral.integral_nonneg
    (by linarith only [bp]) (fun x _ => sq_nonneg _))
  have kn (z : ℝ) : 0≤k z := mul_nonneg (inv_nonneg.mpr bp.le) (intervalIntegral.integral_nonneg ab
    (fun t _ => intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => pow_nonneg (abs_nonneg _) _)))
  have dcap (z : ℝ) (hz : |z-c|≤11*B) : d z≤H/α := by
    apply (le_div_iff₀ ap).mpr
    have H' := outer z hz; dsimp only [F] at H'; nlinarith only [H',kn z]
  have kcap (z : ℝ) (hz : |z-c|≤11*B) : k z≤H := by
    have H' := outer z hz; dsimp only [F] at H'; linarith only [H',mul_nonneg ap.le (dn z)]
  have ds := lower φ hφ p epoch x₀ r a b c B H ab hb hist anti hp pos
    (fun t ht z hz => mass t ht z (by linarith only [hz,bp])) (fun z hz => kcap z (by linarith only [hz,bp]))
  have ks := upper φ hφ p epoch x₀ r a b c B (H/α) H ab hb hist anti (div_nonneg hp ap.le) hp pos mass dcap
    (fun z hz => kcap z (by linarith only [hz,bp]))
  exact pay hp ds ks
end KS.Stability