import KS.Stability.FiniteIntervals.HLGibbsMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Gibbs mass on the true contact square from the height and test moduli
and contact equality. Both moduli are local to the same square. -/
theorem finite_HL_contact_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L temp Kψ KF a b l h t y : ℝ) (hp : 0<temp)
    (ψ χ : ℝ → ℝ → ℝ) (hta : a≤t-temp) (htb : t+temp≤b) (hyl : l≤y-temp) (hyh : y+temp≤h) :
    let F := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc l h) →
    (∀ τ∈Icc a b,∀ z∈Icc l h,0≤χ τ z) → ψ t y=F t y →
    (∀ τ∈Icc (t-temp) (t+temp),∀ z∈Icc (y-temp) (y+temp),
      χ τ z=1 ∧ |ψ τ z-ψ t y|≤Kψ*(|τ-t|+|z-y|) ∧ |F τ z-F t y|≤KF*(|τ-t|+|z-y|)) →
    0≤Kψ → 0≤KF →
    4*temp^2*Real.exp (-(2*(Kψ+KF))) ≤ ∫ τ in a..b,∫ z in l..h,W τ z := by
  intro F W cw hχ contact localMod kψ kF
  apply finite_HL_gibbs_mass φ hφ p s x₀ r L temp (2*(Kψ+KF)) a b l h t y hp ψ χ hta htb hyl hyh cw hχ
  intro τ hτ z hz
  obtain ⟨eq,h₁,h₂⟩ := localMod τ hτ z hz
  have b₁ : |τ-t|≤temp := abs_le.mpr ⟨by linarith only [hτ.1],by linarith only [hτ.2]⟩
  have b₂ : |z-y|≤temp := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have A := mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) kψ
  have B := mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) kF
  refine ⟨eq,?_⟩
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,A,B,contact]
end KS.Stability
