module

public import KS.Semigroup.H2DerivativeSmoothing
public import KS.Foundations.H2Product
import Mathlib.Tactic.Ring

/-! # Compatibility with the original mild nonlinearity at positive lags -/

@[expose] public section
noncomputable section
open MeasureTheory Filter SchwartzMap LineDeriv
open scoped NNReal

namespace KS

theorem endpoint1_eq_evolutionD1 (η : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (f₁ : L1) (f₂ : L2) (hf : (f₁ : ℝ → ℂ) =ᵐ[volume] f₂) :
    endpoint1 η t ht f₁ = evolutionD1 η t ht f₂ := by
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_endpoint1 η t ht f₁, coeFn_fourierL2_evolutionD1 η t ht f₂,
    coeFn_fourierL1_eq_fourierL2 f₁ f₂ hf] with ω h₁ h₂ hF
  simp only [h₁, h₂, hF]

theorem endpoint1H2_eq_evolutionD1ToH2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (f₁ : L1) (f₂ : L2) (hf : (f₁ : ℝ → ℂ) =ᵐ[volume] f₂) :
    endpoint1H2 η t ht f₁ = evolutionD1ToH2 η t ht f₂ :=
  h2ToL2_injective (by
    rw [h2ToL2_endpoint1H2, h2ToL2_evolutionD1ToH2]
    exact endpoint1_eq_evolutionD1 η t ht f₁ f₂ hf)

theorem evolutionD1_h2ToL2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (P : H2) :
    evolutionD1 η t ht (h2ToL2 P) = evolution η t (h2D1 P) := by
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_evolutionD1 η t ht (h2ToL2 P),
    coeFn_fourierL2_evolution η t (h2D1 P), coeFn_fourierL2_h2D1 P] with ω h₁ hm hP
  simp only [h₁, hm, hP, derivativeFrequencyMultiplier, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_assoc, mul_left_comm, mul_comm]

theorem evolutionD3_h2ToL2 (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (P : H2) :
    evolutionD3 η t ht (h2ToL2 P) = evolutionD1 η t ht (h2D2 P) := by
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_evolutionD3 η t ht (h2ToL2 P),
    coeFn_fourierL2_evolutionD1 η t ht (h2D2 P), coeFn_fourierL2_h2D2 P] with ω h₃ h₁ hP
  simp only [h₃, h₁, hP, thirdFrequencyMultiplier_eq_derivative, secondFrequencyMultiplier,
    derivativeFrequencyMultiplier, physicalFrequencyScale, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_pow, Complex.I_sq]
  ring

theorem distribution_secondDerivative_evolutionD1_h2ToL2 (η : ℝ) (t : ℝ≥0)
    (ht : 0 < t) (P : H2) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (evolutionD1 η t ht (h2ToL2 P) : 𝓢'(ℝ, ℂ))) =
      (evolutionD1 η t ht (h2D2 P) : 𝓢'(ℝ, ℂ)) := by
  rw [distribution_secondDerivative_evolutionD1, evolutionD3_h2ToL2]

theorem endpoint1_productL1_h2Square (η : ℝ) (r : ℝ≥0) (hr : 0 < r) (U : H2) :
    endpoint1 η r hr (productL1 (h2ToL2 U) (h2ToL2 U)) =
      evolutionD1 η r hr (h2ToL2 (h2Mul U U)) ∧
    endpoint1 η r hr (productL1 (h2ToL2 U) (h2ToL2 U)) =
      evolution η r (h2D1 (h2Mul U U)) := by
  have h := endpoint1_eq_evolutionD1 η r hr (productL1 (h2ToL2 U) (h2ToL2 U))
    (h2ToL2 (h2Mul U U)) (coeFn_h2ToL2_h2Mul_eq_productL1 U U).symm
  exact ⟨h, h.trans (evolutionD1_h2ToL2 η r hr (h2Mul U U))⟩

theorem distribution_secondDerivative_endpoint1_productL1_h2Square
    (η : ℝ) (r : ℝ≥0) (hr : 0 < r) (U : H2) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
      (endpoint1 η r hr (productL1 (h2ToL2 U) (h2ToL2 U)) : 𝓢'(ℝ, ℂ))) =
        (evolutionD1 η r hr (h2D2 (h2Mul U U)) : 𝓢'(ℝ, ℂ)) := by
  rw [(endpoint1_productL1_h2Square η r hr U).1]
  exact distribution_secondDerivative_evolutionD1_h2ToL2 η r hr (h2Mul U U)

theorem endpoint1_productL1_mildH2Trajectory (η : ℝ) (T : ℝ≥0) (U₀ : H2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T (h2ToL2 U₀) u) (s : TimeInterval T)
    (r : ℝ≥0) (hr : 0 < r) :
    let P := h2TrajectorySquare (mildH2Trajectory η T U₀ u) s
    endpoint1 η r hr (productL1 (u s) (u s)) = evolutionD1 η r hr (h2ToL2 P) ∧
    endpoint1 η r hr (productL1 (u s) (u s)) = evolution η r (h2D1 P) := by
  dsimp only
  have h := endpoint1_eq_evolutionD1 η r hr (productL1 (u s) (u s))
    (h2ToL2 (h2TrajectorySquare (mildH2Trajectory η T U₀ u) s))
    (coeFn_h2ToL2_mildH2TrajectorySquare η T U₀ u hu s).symm
  exact ⟨h, h.trans (evolutionD1_h2ToL2 η r hr _)⟩

theorem endpoint1_productL1_mildH2TrajectoryFrom (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (s : Set.Icc (δ : ℝ) (T : ℝ)) (r : ℝ≥0) (hr : 0 < r) :
    let U := mildH2TrajectoryFrom η δ T hδ f u s
    let P := h2Mul U U
    let uₛ := u (includeTimeIntervalFrom δ T s)
    endpoint1 η r hr (productL1 uₛ uₛ) = evolutionD1 η r hr (h2ToL2 P) ∧
    endpoint1 η r hr (productL1 uₛ uₛ) = evolution η r (h2D1 P) := by
  dsimp only
  simpa only [h2ToL2_mildH2TrajectoryFrom η δ T hδ f u hu s] using
    endpoint1_productL1_h2Square η r hr (mildH2TrajectoryFrom η δ T hδ f u s)

end KS
