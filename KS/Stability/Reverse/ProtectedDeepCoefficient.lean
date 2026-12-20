import KS.Stability.Reverse.DeepCurvatureCoefficient
import KS.Stability.Estimates.ProtectedActualFootError
import KS.Stability.Estimates.StoppedDeepCurvatureBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability
theorem reverse_stopped_deep_coefficient
    (Q a κ c σ g : ℝ) (ha : 0<a) (hg : 0<g ∧ g<1) (hQ₀ : 0 ≤ Q)
    (h₀ : 0 < 4/3-a-2*κ) (h₁ : a+2*κ < 4*c/3)
    (h₂ : 2*κ < a) (h₃ : a+2*κ+8*c < 27*σ) :
    ∃ m : ℝ, 1 < m ∧
      ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
        (t : ℝ) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
          (p s₀ l r : ℝ),
        let V := scaleAmplitude V₀ g n
        1≤V₀ → m ≤ V → l ≤ r → 0 < t →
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
        ∀ᵐ x : ℝ, x ∈ Ioo l r →
          (-(D x/4)-G x+(513*(A x)^4+34*(deriv A x)^2)) ≤
            (-(D x/8)-(G x-G₀ x)-V^(4/3-a-2*κ)/128) := by
  obtain ⟨m₁,hm₁,H₁⟩ := reverse_deep_curvature_coefficient Q a κ c σ hQ₀ h₀ h₁ h₂ h₃
  obtain ⟨m₂,hm₂,H₂⟩ := stopped_deep_curvature_budget ha hg
  refine ⟨max m₁ m₂,hm₁.trans_le (le_max_left _ _),?_⟩
  intro V₀ n φ hφ t j p s₀ l r V h0 hV hlr hpos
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
  exact H₁ φ hφ t j (Fin.last n) p s₀ l r V ((le_max_left _ _).trans hV)
    hlr hpos htI hBuf hw hAges hLast last hΘ hΛ hQ hDeep

theorem reverse_protected_deep_coefficient
    (a κ c σ g : ℝ) (ha : 0<a) (hg : 0<g ∧ g<1)
    (h₀ : 0 < 4/3-a-2*κ) (h₁ : a+2*κ < 4*c/3)
    (h₂ : 2*κ < a) (h₃ : a+2*κ+8*c < 27*σ) :
    ∃ m : ℝ, 1 < m ∧
      ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
        (t : ℝ) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
          (p s₀ l r : ℝ),
        let V := scaleAmplitude V₀ g n
        1≤V₀ → m ≤ V → l ≤ r → 0 < t →
        (∀ i, t ∈ Icc (j i).a (j i).b) →
        (∀ i x, x ∈ Icc l r →
          x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
            Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ))) →
        (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
        (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
        (∀ i, 1 ≤ (j i).age) → ((j (Fin.last n)).L : ℝ)=V →
        (∀ x ∈ Ioo l r,∃ p₀,ProtectedActualFootPast φ hφ p₀ t (x+p*(t-s₀)) V) →
        (∀ x ∈ Ioo l r, (j (Fin.last n)).age*V^(2-κ)/2 ≤ (j (Fin.last n)).bareObservation p s₀ t x) →
        let B := fun x => ∑ i,(j i).observe p s₀ x t
        let A := deriv B
        let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ t) x)^2
        let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ t x)
        let G₀ := fun x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry p s₀ t x)
        ∀ᵐ x : ℝ, x ∈ Ioo l r →
          (-(D x/4)-G x+(513*(A x)^4+34*(deriv A x)^2)) ≤
            (-(D x/8)-(G x-G₀ x)-V^(4/3-a-2*κ)/128) := by
  obtain ⟨Q,hQ,H⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨m,hm,cut⟩ := reverse_stopped_deep_coefficient Q a κ c σ g ha hg (zero_le_one.trans hQ) h₀ h₁ h₂ h₃
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ t j p s₀ l r V h0 hV hlr hpos
  dsimp only
  intro htI hBuf hθ hL hAges hLast past deep
  apply cut V₀ n φ hφ t j p s₀ l r h0 hV hlr hpos htI hBuf hθ hL hAges hLast _ deep
  intro x hx
  obtain ⟨p₀,hV1,hPast,hAmp⟩ := past x hx
  have G := H φ hφ p₀ _ _ V hV1 hPast hAmp 1 (by norm_num)
  simpa only [iteratedDeriv_one, Nat.cast_one,show (1+(1:ℝ)/3)=4/3 by norm_num] using G

end KS.Stability