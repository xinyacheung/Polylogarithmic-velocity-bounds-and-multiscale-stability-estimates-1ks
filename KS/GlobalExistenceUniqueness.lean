module

public import KS.MildSolutions.HeightWeakTime
public import KS.MildSolutions.GlobalHeightProperties

/-! # Global existence and uniqueness for real H¹ initial heights -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

theorem norm_h1ToL2_globalHeight_le_restriction (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (T : ℝ≥0) (t : TimeInterval T) :
    ‖h1ToL2 (globalHeight φ₀ hφ (timeNNReal t))‖ ≤
      ‖globalHeightRestriction T (globalHeight φ₀ hφ)‖ := by
  change ‖h1ToL2 (globalHeightRestriction T (globalHeight φ₀ hφ) t)‖ ≤ _
  exact (norm_h1ToL2_le _).trans ((globalHeightRestriction T (globalHeight φ₀ hφ)).norm_coe_le_norm t)

/-- The real-line H¹ height, its physical slope estimate, and uniqueness among continuous
height trajectories satisfying the fixed Schwartz time-integral equation on each finite window. -/
theorem global_existence_uniqueness (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    let f := h1D1 φ₀
    let hf := h1D1_star_fixed φ₀ hφ
    let G := globalSolution f hf
    let H := globalHeight φ₀ hφ
    H 0 = φ₀ ∧
    (∀ T : ℝ≥0, globalHeightRestriction T H =
      finiteHeightFromGlobalSlope φ₀ G (globalSolution_isWeightedMildSolution f hf) T) ∧
    (∀ τ : ℝ≥0, h1D1 (H τ) = G τ) ∧
    (∀ τ : ℝ≥0, (G τ : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (h1ToL2 (H τ) : 𝓢'(ℝ, ℂ))) ∧
    (∀ τ : ℝ≥0, star (h1ToL2 (H τ)) = h1ToL2 (H τ)) ∧
    (∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T H)) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h1ToL2 (H (timeNNReal t)) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
        ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T (globalRestriction T G) t s) ∧
    (∀ τ : ℝ≥0, ‖h1D1 (H τ)‖ ≤ Real.exp ((1 / 4 : ℝ) * (τ : ℝ)) * ‖h1D1 φ₀‖) ∧
    (∀ T τ : ℝ≥0, τ ≤ T → ‖h1D1 (H τ)‖ ≤ Real.exp ((1 / 4 : ℝ) * (T : ℝ)) * ‖h1D1 φ₀‖) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T), ‖h1ToL2 (H (timeNNReal t))‖ ≤ ‖globalHeightRestriction T H‖) ∧
    (∀ Ψ : C(ℝ≥0, H1),
      (∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Ψ)) → Ψ = H) ∧
    (∃! Φ : C(ℝ≥0, H1), ∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Φ)) :=
  ⟨globalHeight_initial φ₀ hφ, globalHeightRestriction_globalHeight φ₀ hφ, globalHeight_slope φ₀ hφ,
    globalHeight_derivative φ₀ hφ, globalHeight_real φ₀ hφ, globalHeight_schwartzIntegral φ₀ hφ,
    globalHeight_integral φ₀ hφ, norm_h1D1_globalHeight_le_exp φ₀ hφ,
    norm_h1D1_globalHeight_le_exp_of_le φ₀ hφ, norm_h1ToL2_globalHeight_le_restriction φ₀ hφ,
    eq_globalHeight_of_schwartzIntegral φ₀ hφ,
    ⟨globalHeight φ₀ hφ, globalHeight_schwartzIntegral φ₀ hφ, eq_globalHeight_of_schwartzIntegral φ₀ hφ⟩⟩

theorem hasDerivAt_globalHeightWeakTestValue (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (T : ℝ≥0) (ψ : Schwartz)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 (T : ℝ)) :
    HasDerivAt (heightWeakTestValue T (globalHeightRestriction T (globalHeight φ₀ hφ)) ψ)
      (heightWeakTestRHS T (globalHeightRestriction T (globalHeight φ₀ hφ)) ψ r) r :=
  hasDerivAt_heightWeakTestValue T φ₀ (globalHeightRestriction T (globalHeight φ₀ hφ))
    (globalHeight_schwartzIntegral φ₀ hφ T) ψ r hr

theorem globalHeightWeakTest_integrationByParts (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (T : ℝ≥0) (ψ : Schwartz) (ζ ζ' : ℝ → ℂ)
    (hζ : ContinuousOn ζ (Set.Icc 0 (T : ℝ)))
    (hζ' : ContinuousOn ζ' (Set.Icc 0 (T : ℝ)))
    (hdζ : ∀ r ∈ Set.Ioo 0 (T : ℝ), HasDerivAt ζ (ζ' r) r) :
    (∫ s : ℝ in 0..(T : ℝ),
      ζ' s * heightWeakTestValue T (globalHeightRestriction T (globalHeight φ₀ hφ)) ψ s +
        ζ s * heightWeakTestRHS T (globalHeightRestriction T (globalHeight φ₀ hφ)) ψ s) =
      ζ (T : ℝ) * schwartzTestL2 ψ (h1ToL2 (globalHeight φ₀ hφ T)) -
        ζ 0 * schwartzTestL2 ψ (h1ToL2 φ₀) := by
  simpa only [globalHeightRestriction_terminalTime] using
    heightWeakTest_integrationByParts T φ₀ (globalHeightRestriction T (globalHeight φ₀ hφ))
      (globalHeight_schwartzIntegral φ₀ hφ T) ψ ζ ζ' hζ hζ' hdζ

theorem globalHeightWeakTest_separated (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (T : ℝ≥0) (ψ : Schwartz) (ζ ζ' : ℝ → ℂ)
    (hζ : ContinuousOn ζ (Set.Icc 0 (T : ℝ)))
    (hζ' : ContinuousOn ζ' (Set.Icc 0 (T : ℝ)))
    (hdζ : ∀ r ∈ Set.Ioo 0 (T : ℝ), HasDerivAt ζ (ζ' r) r)
    (hζ₀ : ζ 0 = 0) (hζT : ζ (T : ℝ) = 0) :
    (∫ s : ℝ in 0..(T : ℝ),
      let U := globalHeightRestriction T (globalHeight φ₀ hφ) (Set.projIcc 0 (T : ℝ) T.property s);
      -ζ' s * schwartzTestL2 ψ (h1ToL2 U) +
        ζ s * schwartzTestL2 (schwartzDerivative 2 ψ + schwartzDerivative 4 ψ) (h1ToL2 U) +
        ζ s * schwartzTestL1 ψ (productL1 (h1D1 U) (h1D1 U))) = 0 :=
  heightWeakTest_separated T φ₀ (globalHeightRestriction T (globalHeight φ₀ hφ))
    (globalHeight_schwartzIntegral φ₀ hφ T) ψ ζ ζ' hζ hζ' hdζ hζ₀ hζT

end KS
