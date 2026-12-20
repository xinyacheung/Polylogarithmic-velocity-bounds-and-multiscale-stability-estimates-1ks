import KS.Stability.DeepWings.DeepLinearCost
import KS.Stability.Estimates.ProtectedStoppedMeasuredDeep
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability
theorem stopped_deep_linear_payment {a g κ : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t : ℝ) (Y : ℝ → ℝ),
      let V := scaleAmplitude V₀ g n
      let Θ := ∑ i,(j i).θ
      0<t → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ᵐ x ∂volume,(Y x≠0 ∨ deriv Y x≠0) → ∃ p,ProtectedActualFootPast φ hφ p t x V) →
      Differentiable ℝ Y → (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) →
      (∀ u v,AbsolutelyContinuousOnInterval Y u v) → (∀ u v,AbsolutelyContinuousOnInterval (deriv Y) u v) →
      MemLp Y 2 volume → MemLp (deriv Y) 2 volume → MemLp (deriv (deriv Y)) 2 volume →
      -(Θ/2)*(∫ x,physicalKSHeightLinearTerm φ hφ t x*(Y x)^2)≤(∫ x,(deriv (deriv Y) x)^2)/16+
        (V^(4/3-a-2*κ)/256)*(∫ x,(Y x)^2) := by
  obtain ⟨B,m,hB,hm,P⟩ := stopped_supported_linear_pressure ha hg
  obtain ⟨l,hl,Q⟩ := deep_linear_cost hB hκ hE
  refine ⟨max m l,hm.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j t Y V Θ ht h0 hV w cap past dy d₂ ac ac₁ N N₁ N₂
  have H := P V₀ n φ hφ j t Y ht h0 ((le_max_left ..).trans hV) w cap past dy d₂ ac ac₁ N N₁ N₂
  exact H.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (Q V ((le_max_right ..).trans hV))
    (integral_nonneg (fun _ => sq_nonneg _))))
end KS.Stability