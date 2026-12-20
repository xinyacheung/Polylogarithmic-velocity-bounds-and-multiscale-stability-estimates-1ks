import KS.Stability.Estimates.StoppedDeepJointPayment
import KS.Stability.Estimates.ProtectedActualFootError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability
theorem protected_stopped_deep_payment
    (a κ c σ g : ℝ) (ha : 0<a) (hg : 0<g ∧ g<1)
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
        (∀ x ∈ Ioo l r,∃ p₀,ProtectedActualFootPast φ hφ p₀ t (x+p*(t-s₀)) V) →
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
  obtain ⟨Q,hQ,H⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨m,hm,cut⟩ := stopped_deep_joint_curvature_payment Q a κ c σ g ha hg (zero_le_one.trans hQ) h₀ h₁ h₂ h₃
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ s T P₀ P hP t₀ j p s₀ l r χ V h0 hV hlr hpos
  dsimp only
  intro htI hBuf hθ hL hAges hLast past deep
  apply cut V₀ n φ hφ s T P₀ P hP t₀ j p s₀ l r χ h0 hV hlr hpos htI hBuf hθ hL hAges hLast _ deep
  intro x hx
  obtain ⟨p₀,hV1,hPast,hAmp⟩ := past x hx
  have G := H φ hφ p₀ _ _ V hV1 hPast hAmp 1 (by norm_num)
  simpa only [iteratedDeriv_one, Nat.cast_one,show (1+(1:ℝ)/3)=4/3 by norm_num] using G
end KS.Stability