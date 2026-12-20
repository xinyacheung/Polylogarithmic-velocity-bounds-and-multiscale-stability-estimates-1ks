module

public import KS.MildSolutions.GlobalHeight
public import KS.HeightEquation
import KS.MildSolutions.HeightWeakUniqueness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # The actual global height, its fixed-test equation and uniqueness -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

theorem heightFromGlobalSlope_schwartzIntegral (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G))
    (T : ℝ≥0) :
    IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T (heightFromGlobalSlope φ₀ G hG)) := by
  rw [globalHeightRestriction_heightFromGlobalSlope]
  exact (mildHeightH1Trajectory_schwartzIntegral T φ₀ (h1D1 φ₀) (globalRestriction T G) (hG T) rfl).2

/-- The global height of a physically real initial height, built from the original global slope. -/
def globalHeight (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) : C(ℝ≥0, H1) :=
  let f := h1D1 φ₀
  let hf := h1D1_star_fixed φ₀ hφ
  heightFromGlobalSlope φ₀ (globalSolution f hf) (globalSolution_isWeightedMildSolution f hf)

theorem globalHeightRestriction_globalHeight (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (T : ℝ≥0) :
    globalHeightRestriction T (globalHeight φ₀ hφ) =
      finiteHeightFromGlobalSlope φ₀ (globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ))
        (globalSolution_isWeightedMildSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ)) T :=
  globalHeightRestriction_heightFromGlobalSlope T φ₀ _ _

theorem globalHeight_initial (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    globalHeight φ₀ hφ 0 = φ₀ := by
  unfold globalHeight
  exact heightFromGlobalSlope_initial φ₀ _ _

theorem globalHeight_slope (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (τ : ℝ≥0) :
    h1D1 (globalHeight φ₀ hφ τ) = globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ) τ := by
  unfold globalHeight
  exact h1D1_heightFromGlobalSlope φ₀ _ _ τ

theorem globalHeight_derivative (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (τ : ℝ≥0) :
    (globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ) τ : 𝓢'(ℝ, ℂ)) =
      ∂_{(1 : ℝ)} (h1ToL2 (globalHeight φ₀ hφ τ) : 𝓢'(ℝ, ℂ)) := by
  unfold globalHeight
  exact heightFromGlobalSlope_derivative φ₀ _ _ τ

theorem globalHeight_integral (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (T : ℝ≥0) (t : TimeInterval T) :
    h1ToL2 (globalHeight φ₀ hφ (timeNNReal t)) =
      evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
        ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T
          (globalRestriction T (globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ))) t s := by
  unfold globalHeight
  exact heightFromGlobalSlope_integral φ₀ _ _ T t

theorem globalHeight_schwartzIntegral (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (T : ℝ≥0) : IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T (globalHeight φ₀ hφ)) := by
  unfold globalHeight
  exact heightFromGlobalSlope_schwartzIntegral φ₀ _ _ T

theorem globalHeight_real (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (τ : ℝ≥0) :
    star (h1ToL2 (globalHeight φ₀ hφ τ)) = h1ToL2 (globalHeight φ₀ hφ τ) := by
  change star (h1ToL2 (globalHeightRestriction τ (globalHeight φ₀ hφ) (terminalTime τ))) =
    h1ToL2 (globalHeightRestriction τ (globalHeight φ₀ hφ) (terminalTime τ))
  rw [globalHeightRestriction_globalHeight]
  let f := h1D1 φ₀
  let hf := h1D1_star_fixed φ₀ hφ
  exact mildHeightH1Trajectory_real τ φ₀ f (globalRestriction τ (globalSolution f hf))
    (globalSolution_isWeightedMildSolution f hf τ) rfl hφ
    (real_globalRestriction_globalSolution f hf τ) (terminalTime τ)

theorem norm_h1D1_globalHeight_le_exp (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (τ : ℝ≥0) :
    ‖h1D1 (globalHeight φ₀ hφ τ)‖ ≤ Real.exp ((1 / 4 : ℝ) * (τ : ℝ)) * ‖h1D1 φ₀‖ := by
  rw [globalHeight_slope]
  exact norm_globalSolution_le_exp (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ) τ

theorem norm_h1D1_globalHeight_le_exp_of_le (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (T τ : ℝ≥0) (hτT : τ ≤ T) :
    ‖h1D1 (globalHeight φ₀ hφ τ)‖ ≤ Real.exp ((1 / 4 : ℝ) * (T : ℝ)) * ‖h1D1 φ₀‖ :=
  (norm_h1D1_globalHeight_le_exp φ₀ hφ τ).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show (τ : ℝ) ≤ (T : ℝ) from hτT) (by norm_num)))
      (norm_nonneg _))

theorem norm_heightFromGlobalSlope_sub_evolution_le (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G))
    (T : ℝ≥0) (t : TimeInterval T) :
    ‖h1ToL2 (heightFromGlobalSlope φ₀ G hG (timeNNReal t)) - evolution 0 (timeNNReal t) (h1ToL2 φ₀)‖ ≤
      (8 / 7 : ℝ) * smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * (T : ℝ)) *
        ‖globalRestriction T G‖ ^ 2 * (t : ℝ) ^ (7 / 8 : ℝ) := by
  have hdiff :
      h1ToL2 (heightFromGlobalSlope φ₀ G hG (timeNNReal t)) - evolution 0 (timeNNReal t) (h1ToL2 φ₀) =
        -heightDuhamelValue T (globalRestriction T G) t := by
    rw [h1ToL2_heightFromGlobalSlope_formula, heightL2Trajectory, ContinuousMap.sub_apply,
      linearTrajectory_apply, heightDuhamelTrajectory_apply]
    abel
  rw [hdiff, norm_neg]
  exact norm_heightDuhamelValue_le T (globalRestriction T G) t

theorem exists_globalHeight_with_properties (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    let f := h1D1 φ₀
    let hf := h1D1_star_fixed φ₀ hφ
    let G := globalSolution f hf
    ∃ Φ : C(ℝ≥0, H1),
      Φ 0 = φ₀ ∧
      (∀ τ, h1D1 (Φ τ) = G τ) ∧
      (∀ τ, (G τ : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (h1ToL2 (Φ τ) : 𝓢'(ℝ, ℂ))) ∧
      (∀ τ, star (h1ToL2 (Φ τ)) = h1ToL2 (Φ τ)) ∧
      (∀ T, globalHeightRestriction T Φ =
        finiteHeightFromGlobalSlope φ₀ G (globalSolution_isWeightedMildSolution f hf) T) ∧
      (∀ (T : ℝ≥0) (t : TimeInterval T),
        h1ToL2 (Φ (timeNNReal t)) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
          ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T (globalRestriction T G) t s) ∧
      (∀ T, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Φ)) ∧
      (∀ τ, ‖h1D1 (Φ τ)‖ ≤ Real.exp ((1 / 4 : ℝ) * (τ : ℝ)) * ‖f‖) :=
  ⟨globalHeight φ₀ hφ, globalHeight_initial φ₀ hφ, globalHeight_slope φ₀ hφ,
    globalHeight_derivative φ₀ hφ, globalHeight_real φ₀ hφ, globalHeightRestriction_globalHeight φ₀ hφ,
    globalHeight_integral φ₀ hφ, globalHeight_schwartzIntegral φ₀ hφ, norm_h1D1_globalHeight_le_exp φ₀ hφ⟩

theorem globalHeight_unique_of_schwartzIntegral (φ₀ : H1) (Φ Ψ : C(ℝ≥0, H1))
    (hΦ : ∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Φ))
    (hΨ : ∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Ψ)) :
    Φ = Ψ := by
  apply ContinuousMap.ext
  intro τ
  have h := height_unique_of_schwartzIntegral τ φ₀
    (globalHeightRestriction τ Φ) (globalHeightRestriction τ Ψ) (hΦ τ) (hΨ τ)
  simpa only [globalHeightRestriction_terminalTime] using
    congrArg (fun U : C(TimeInterval τ, H1) => U (terminalTime τ)) h

theorem eq_globalHeight_of_schwartzIntegral (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (Ψ : C(ℝ≥0, H1))
    (hΨ : ∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Ψ)) :
    Ψ = globalHeight φ₀ hφ :=
  globalHeight_unique_of_schwartzIntegral φ₀ Ψ (globalHeight φ₀ hφ) hΨ (globalHeight_schwartzIntegral φ₀ hφ)

theorem existsUnique_globalHeightSchwartzIntegralSolution (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ∃! Φ : C(ℝ≥0, H1), ∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Φ) :=
  ⟨globalHeight φ₀ hφ, globalHeight_schwartzIntegral φ₀ hφ,
    fun Ψ hΨ => eq_globalHeight_of_schwartzIntegral φ₀ hφ Ψ hΨ⟩

end KS
