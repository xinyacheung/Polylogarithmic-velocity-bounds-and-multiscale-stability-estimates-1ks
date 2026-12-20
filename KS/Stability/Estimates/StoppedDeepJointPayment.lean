import KS.Stability.Estimates.StoppedDeepCurvatureBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability
theorem stopped_deep_joint_curvature_payment
    (Q a κ c σ g : ℝ) (ha : 0<a) (hg : 0<g ∧ g<1) (hQ₀ : 0 ≤ Q)
    (h₀ : 0 < 4/3-a-2*κ) (h₁ : a+2*κ < 4*c/3)
    (h₂ : 2*κ < a) (h₃ : a+2*κ+8*c < 27*σ) :
    ∃ m : ℝ, 1 < m ∧
      ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
        (s T : ℝ≥0) (P₀ : H1) (P : C(TimeInterval T,H1)),
        IsPhysicalLinearizedHeight φ hφ s T P₀ P →
        ∀ (t₀ : TimeInterval T) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
          (p s₀ l r : ℝ) (χ : ℝ → ℝ),
        let V := scaleAmplitude V₀ g n
        1≤V₀ → m ≤ V → l ≤ r → 0 < (s : ℝ)+(t₀ : ℝ) →
        let t := (s : ℝ)+(t₀ : ℝ)
        (∀ i, t ∈ Icc (j i).a (j i).b) →
        (∀ i x, x ∈ Icc l r →
          x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
            Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ))) →
        (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
        (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
        (∀ i, 1 ≤ (j i).age) → ((j (Fin.last n)).L : ℝ)=V →
        (∀ x ∈ Ioo l r, |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))| ≤ Q*V^(4/3 : ℝ)) →
        (∀ x ∈ Ioo l r, (j (Fin.last n)).age*V^(2-κ)/2 ≤ (j (Fin.last n)).bareObservation p s₀ t x) →
        let B := fun x => ∑ i,(j i).observe p s₀ x t
        let A := deriv B
        let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ t) x)^2
        let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ t x)
        let G₀ := fun x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry p s₀ t x)
        let Y := fun x => Real.exp (-B x)*χ x*physicalLinearizedHeightGalileanValue s T P p s₀ (t,x)
        ∀ᵐ x : ℝ, x ∈ Ioo l r →
          (-(D x/4)-G x+(513*(A x)^4+34*(deriv A x)^2))*(Y x)^2 ≤
            (-(D x/8)-(G x-G₀ x)-V^(4/3-a-2*κ)/128)*(Y x)^2 := by
  obtain ⟨m₁,hm₁,H₁⟩ := physicalKS_finite_deep_joint_curvature_payment Q a κ c σ hQ₀ h₀ h₁ h₂ h₃
  obtain ⟨m₂,hm₂,H₂⟩ := stopped_deep_curvature_budget ha hg
  refine ⟨max m₁ m₂,hm₁.trans_le (le_max_left _ _),?_⟩
  intro V₀ n φ hφ s T P₀ P hP t₀ j p s₀ l r χ V h0 hV hlr hpos
  dsimp only
  intro htI hBuf hθ hL hAges hLast hQ hDeep
  have hm₂V := (le_max_right m₁ m₂).trans hV
  obtain ⟨hΘ,hΛ⟩ := H₂ V₀ n φ hφ j h0 hm₂V hθ hL
  have hp := scaleAmplitude_prefix_ge h0 hg hm₂V
  have hw (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [hθ]
    exact Real.rpow_nonneg ((zero_lt_one.trans hm₂).le.trans (hp i.val (Nat.le_of_lt_succ i.isLt))) _
  have last : (j (Fin.last n)).θ=V^(-2/3-a) := by
    rw [hθ]
    change V^(-(2/3+a))=_
    rw [show -(2/3+a) = -2/3-a by ring]
  exact H₁ φ hφ s T P₀ P hP t₀ j (Fin.last n) p s₀ l r V χ ((le_max_left _ _).trans hV)
    hlr hpos htI hBuf hw hAges hLast last hΘ hΛ hQ hDeep
end KS.Stability