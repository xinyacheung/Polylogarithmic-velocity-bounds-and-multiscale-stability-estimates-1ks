import KS.Stability.FiniteIntervals.HLJointRingCurrents
import KS.Stability.FiniteIntervals.HLTrueMeanCurrent
open Set MeasureTheory
namespace KS.Stability
/-- Uniform bound for the ring current in the measure used for both signed budgets. -/
theorem finite_HL_product_ring_currents :
    ∃ K : ℝ, 0≤K ∧ ∀ {t y w temp drop c M : ℝ}, 0<w → w≤1 → 0<temp → 0<c → 0≤M →
    ∀ (F ψ f g : ℝ → ℝ → ℝ),
    let χ := hLCut t y w
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    let J := fun s z => Real.exp ((ψ s z-F s z)/temp)*
      (deriv (fun j => χ j z) s*f s z+deriv (χ s) z*g s z)
    let S := Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w)
    let μ := (volume.restrict (Ioc (t-3*w) (t+3*w))).prod (volume.restrict (Ioc (y-3*w) (y+3*w)))
    ContinuousOn (Function.uncurry W) S → ContinuousOn (Function.uncurry J) S →
    c*temp^2≤∫ z,W z.1 z.2 ∂μ → 4*temp*Real.log (1/temp)≤drop →
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w),
      deriv (fun v => χ v z) s≠0 ∨ deriv (χ s) z≠0 →
      ψ s z-F s z≤-drop ∧ |f s z|+|g s z|≤M) →
    |∫ z,J z.1 z.2 ∂μ|/(∫ z,W z.1 z.2 ∂μ)≤(36*(K*M)/c)*temp^2 := by
  obtain ⟨K,hK,rule⟩ := finite_HL_joint_ring_currents
  refine ⟨K,hK,?_⟩
  intro t y w temp drop c M hw w₁ hp hc hM F ψ f g χ W J S μ cW cJ mass floor data
  have ab : t-3*w≤t+3*w := by linarith
  have lh : y-3*w≤y+3*w := by linarith
  rw [(finite_HL_rectangle_integrals ab lh W cW).2.2.2] at mass ⊢
  rw [(finite_HL_rectangle_integrals ab lh J cJ).2.2.2]
  exact rule hw w₁ hp hc hM F ψ f g mass floor data
end KS.Stability
