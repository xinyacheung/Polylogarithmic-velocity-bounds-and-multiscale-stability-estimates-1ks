import KS.Stability.FiniteIntervals.HLActualCapMassOfJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_joint_height (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h M E : ℝ} (hL : 0<L) (hM : 0≤M) (hE : 0≤E)
    (htime : ∀ s∈Icc a b,0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    (∀ τ∈Icc a b,∀ z∈Icc l h, |U τ z|≤M ∧
        |-(L^3)⁻¹*iteratedDeriv 3 (U τ) z-(r^2/L)*deriv (U τ) z|≤E) →
    ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc l h) := by
  intro F U cap
  have K := finite_HL_height_modulus φ hφ hL hM hE htime cap
  have hf : LipschitzOnWith ⟨M^2/2+E+M,by positivity⟩ (Function.uncurry F) (Icc a b ×ˢ Icc l h) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv u hu
    rw [Real.dist_eq]
    change |F v.1 v.2-F u.1 u.2| ≤ (M^2/2+E+M) * dist v u
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,add_mul]
    exact (K u.1 hu.1 v.1 hv.1 u.2 hu.2 v.2 hv.2).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) (mul_le_mul_of_nonneg_left (le_max_right ..) hM))
  exact hf.continuousOn

end KS.Stability
