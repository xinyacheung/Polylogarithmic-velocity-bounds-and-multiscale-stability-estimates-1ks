import KS.Stability.FiniteIntervals.ProtectedHLGibbsWeight
import KS.Stability.FiniteIntervals.ProtectedHLRectangleFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Both true mean equations on exactly the rectangle of one Gibbs test.
The two cutoff currents retain their signs and the same exponential. -/
theorem finite_HL_gibbs_mean_equations (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp a b l h : ℝ} (hL : 0<L) (ab : a≤b) (lh : l≤h)
    (htime : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (ψ χ ψt ψx χt χx : ℝ → ℝ → ℝ) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    let e := fun t x => -(L^3)⁻¹*iteratedDeriv 3 (U t) x-(r^2/L)*deriv (U t) x
    let X := fun t x => W t x*(ψx t x-U t x)/temp+Real.exp ((ψ t x-F t x)/temp)*χx t x
    let T := fun t x => W t x*(ψt t x+(U t x)^2/2-e t x)/temp+Real.exp ((ψ t x-F t x)/temp)*χt t x
    (∀ t∈Icc a b,∀ x∈Icc l h,
      HasDerivAt (fun v => ψ v x) (ψt t x) t ∧ HasDerivAt (ψ t) (ψx t x) x ∧
      HasDerivAt (fun v => χ v x) (χt t x) t ∧ HasDerivAt (χ t) (χx t x) x) →
    (∀ x∈Icc l h,χ a x=0 ∧ χ b x=0) → (∀ t∈Icc a b,χ t l=0 ∧ χ t h=0) →
    Integrable (Function.uncurry T) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))) →
    (∀ x∈Icc l h, IntervalIntegrable (fun t => T t x) volume a b) →
    (∀ t∈Icc a b, IntervalIntegrable (X t) volume l h) →
    (∫ t in a..b,∫ x in l..h,T t x)=0 ∧ (∫ t in a..b,∫ x in l..h,X t x)=0 := by
  intro F U W e X T jets bt bx int₁ int₂ int₃
  have H (t) (ht : t∈Icc a b) x (hx : x∈Icc l h) := by
    obtain ⟨jt,jx,kt,kx⟩ := jets t ht x hx
    exact physicalKS_finiteProtectedHL_gibbs_weight_derivatives φ hφ (p:=p) (x₀:=x₀)
      (temp:=temp) hL (htime t ht) ψ χ jt jx kt kx
  apply finiteProtectedHL_zero_boundary_flux ab lh W W T X int₁ int₂ int₃
  · intro x hx t ht
    convert (H t ht x hx).1 using 1
    dsimp only [T,e,U,F,W]
    ring
  · intro t ht x hx
    exact (H t ht x hx).2
  · intro x hx
    dsimp only [W,finiteProtectedHLGibbsWeight]
    rw [(bt x hx).1,(bt x hx).2,mul_zero,mul_zero]
  · intro t ht
    dsimp only [W,finiteProtectedHLGibbsWeight]
    rw [(bx t ht).1,(bx t ht).2,mul_zero,mul_zero]
end KS.Stability
