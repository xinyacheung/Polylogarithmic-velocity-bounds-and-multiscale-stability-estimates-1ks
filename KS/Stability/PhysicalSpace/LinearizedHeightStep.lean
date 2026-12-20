import KS.Stability.PhysicalSpace.LinearizedHeightUniformStep

open MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- The linearized weak integrand, evaluated on the genuine W34 background at
the time of this primitive. Its positive-time coefficient identification is the
one in LinearizedHeightPhysicalCoefficient. -/
noncomputable def linearizedHeightWeakRHS (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P : C(TimeInterval T, H1)) (ψ : Schwartz) (r' : ℝ) : ℂ :=
  let r := Set.projIcc 0 (T : ℝ) T.property r'
  let u := shiftedKSHeightSlope φ₀ hφ s T r
  let z := h1D1 (P r)
  schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (P r)) -
    schwartzTestL1 ψ (productL1 u z + productL1 z u)

theorem continuous_linearizedHeightWeakRHS (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P : C(TimeInterval T, H1)) (ψ : Schwartz) :
    Continuous (linearizedHeightWeakRHS φ₀ hφ s T P ψ) := by
  let f := P.continuous.comp (continuous_projIcc : Continuous
    (Set.projIcc 0 (T : ℝ) T.property))
  let u := (shiftedKSHeightSlope φ₀ hφ s T).continuous.comp
    (continuous_projIcc : Continuous (Set.projIcc 0 (T : ℝ) T.property))
  let z := h1D1.continuous.comp f
  exact ((schwartzTestL2 (schwartzLinear 0 ψ)).continuous.comp (h1ToL2.continuous.comp f)).sub
    ((schwartzTestL1 ψ).continuous.comp
      ((productL1.continuous.comp u).clm_apply z |>.add
        ((productL1.continuous.comp z).clm_apply u)))

/-- Weak form with the true initial trace, and reality of every slice. -/
def IsPhysicalLinearizedHeight (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1)) : Prop :=
  P (initialTime T) = P₀ ∧
  (∀ t, star (h1ToL2 (P t)) = h1ToL2 (P t)) ∧
  ∀ (ψ : Schwartz) (t : TimeInterval T),
    schwartzTestL2 ψ (h1ToL2 (P t)) - schwartzTestL2 ψ (h1ToL2 P₀) =
      ∫ r' : ℝ in 0..(t : ℝ), linearizedHeightWeakRHS φ₀ hφ s T P ψ r'

theorem exists_physical_linearizedHeight_on_admissible_step (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (hsmall : 2 * duhamelBound 0 T * ‖shiftedKSHeightSlope φ₀ hφ s T‖ ≤ 1 / 2)
    (P₀ : H1) (hP₀ : star (h1ToL2 P₀) = h1ToL2 P₀) :
    ∃ P : C(TimeInterval T, H1), IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P := by
  obtain ⟨z, _, _, P, hinit, hdz, hl, hr⟩ :=
    exists_real_linearizedHeight_mild T _ (real_shiftedKSHeightSlope φ₀ hφ s T)
      P₀ hP₀ hsmall
  refine ⟨P, hinit, hr, ?_⟩
  exact linearizedHeight_mild_schwartz_integral T _ z P₀ P hl hdz


end KS.Stability
