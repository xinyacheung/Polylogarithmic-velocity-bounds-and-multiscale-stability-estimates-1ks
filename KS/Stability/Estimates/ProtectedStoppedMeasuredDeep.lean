import KS.Stability.Estimates.ProtectedStoppedDeepPayment
import KS.Stability.PhysicalSpace.ActualFiniteMeasuredDeepPayment
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability
theorem protected_stopped_measured_deep_payment
    (a κ c σ g : ℝ) (ha : 0<a) (hg : 0<g ∧ g<1)
    (h₀ : 0 < 4/3-a-2*κ) (h₁ : a+2*κ < 4*c/3)
    (h₂ : 2*κ < a) (h₃ : a+2*κ+8*c < 27*σ) :
    ∃ m : ℝ, 1 < m ∧
      ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
        (s T : ℝ≥0) (P₀ : H1) (P : C(TimeInterval T,H1)),
        IsPhysicalLinearizedHeight φ hφ s T P₀ P →
        ∀ (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
          (p s₀ l r u v : ℝ) (χ : ℝ → ℝ),
        let V := scaleAmplitude V₀ g n
        Continuous χ → 0<u → 1≤V₀ → m ≤ V → l ≤ r → (s : ℝ) ≤ u → v ≤ (s : ℝ)+T →
        (∀ t ∈ Icc u v, ∀ i, t ∈ Icc (j i).a (j i).b) →
        (∀ t ∈ Ioo u v, ∀ i x, x ∈ Icc l r →
          x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
            Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ))) →
        (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
        (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
        (∀ i, 1 ≤ (j i).age) → ((j (Fin.last n)).L : ℝ)=V →
        (∀ t ∈ Ioo u v, ∀ x ∈ Ioo l r,
          ∃ p₀,ProtectedActualFootPast φ hφ p₀ t (x+p*(t-s₀)) V) →
        (∀ t ∈ Ioo u v, ∀ x ∈ Ioo l r,
          (j (Fin.last n)).age*V^(2-κ)/2 ≤ (j (Fin.last n)).bareObservation p s₀ t x) →
        let B := fun t x => ∑ i,(j i).observe p s₀ x t
        let D := fun z : ℝ × ℝ => ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ z.1) z.2)^2
        let G := fun z : ℝ × ℝ => ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ z.1 z.2)
        let G₀ := fun z : ℝ × ℝ => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry p s₀ z.1 z.2)
        let Y := fun z : ℝ × ℝ =>
          Real.exp (-B z.1 z.2)*χ z.2*physicalLinearizedHeightGalileanValue s T P p s₀ z
        let F := fun z : ℝ × ℝ =>
          (-(D z/4)-G z+(513*(physicalFiniteJointSlopeRep j p s₀ z)^4+34*(physicalFiniteJointCurvatureRep j p s₀ z)^2))*(Y z)^2
        let J := fun z : ℝ × ℝ =>
          (-(D z/8)-(G z-G₀ z)-V^(4/3-a-2*κ)/128)*(Y z)^2
        let μ := (volume.restrict (Ioo u v)).prod (volume.restrict (Ioo l r))
        (∫ z,F z ∂μ) ≤ ∫ z,J z ∂μ := by
  obtain ⟨Q,hQ,H⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨m₁,hm₁,H₁⟩ := physicalKS_finite_deep_spacetime_curvature_payment_measured Q a κ c σ (zero_le_one.trans hQ) h₀ h₁ h₂ h₃
  obtain ⟨m₂,hm₂,H₂⟩ := stopped_deep_curvature_budget ha hg
  refine ⟨max m₁ m₂,hm₁.trans_le (le_max_left _ _),?_⟩
  intro V₀ n φ hφ s T P₀ P hP j p s₀ l r u v χ V hχ hp h0 hV hlr hu hv hWin hBuf hθ hL hAges hLast past deep
  have hm₂V := (le_max_right m₁ m₂).trans hV
  obtain ⟨hΘ,hΛ⟩ := H₂ V₀ n φ hφ j h0 hm₂V hθ hL
  have pre := scaleAmplitude_prefix_ge h0 hg hm₂V
  have hw (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [hθ]
    exact Real.rpow_nonneg ((zero_lt_one.trans hm₂).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _
  have last : (j (Fin.last n)).θ=V^(-2/3-a) := by
    rw [hθ]
    change V^(-(2/3+a))=_
    rw [show -(2/3+a) = -2/3-a by ring]
  apply H₁ φ hφ s T P₀ P hP j (Fin.last n) p s₀ l r u v V χ hχ hp ((le_max_left _ _).trans hV)
    hlr hu hv hWin hBuf hw hAges hLast last hΘ hΛ _ deep
  intro t ht x hx
  obtain ⟨p₀,hV1,hPast,hAmp⟩ := past t ht x hx
  have G := H φ hφ p₀ _ _ V hV1 hPast hAmp 1 (by norm_num)
  simpa only [iteratedDeriv_one,Nat.cast_one,show (1+(1:ℝ)/3)=4/3 by norm_num] using G
end KS.Stability