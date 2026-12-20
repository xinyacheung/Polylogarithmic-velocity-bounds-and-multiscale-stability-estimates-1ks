module

public import KS.MildSolutions.HeightWeakUniqueness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The scalar time interpretation of the fixed-Schwartz height equation -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

/-- The physical height tested against one fixed spatial Schwartz function. -/
def heightWeakTestValue (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (ψ : Schwartz) (r : ℝ) : ℂ :=
  schwartzTestL2 ψ (h1ToL2 (Φ (Set.projIcc 0 (T : ℝ) T.property r)))

/-- The linear and quadratic terms of the height equation against the same test. -/
def heightWeakTestRHS (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (ψ : Schwartz) (r : ℝ) : ℂ :=
  let U := Φ (Set.projIcc 0 (T : ℝ) T.property r)
  schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 U) -
    schwartzTestL1 ψ (productL1 (h1D1 U) (h1D1 U))

theorem continuous_heightWeakTestValue (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (ψ : Schwartz) :
    Continuous (heightWeakTestValue T Φ ψ) :=
  (schwartzTestL2 ψ).continuous.comp
    (continuous_trajectoryExtend T (heightValueTrajectory T Φ))

theorem continuous_heightWeakTestRHS (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (ψ : Schwartz) :
    Continuous (heightWeakTestRHS T Φ ψ) := by
  have ha := continuous_trajectoryExtend T (heightValueTrajectory T Φ)
  have hv := continuous_trajectoryExtend T (heightSlopeTrajectory T Φ)
  exact ((schwartzTestL2 (schwartzLinear 0 ψ)).continuous.comp ha).sub
    ((schwartzTestL1 ψ).continuous.comp ((productL1.continuous.comp hv).clm_apply hv))

theorem intervalIntegrable_heightWeakTestValue (T : ℝ≥0) (Φ : C(TimeInterval T, H1))
    (ψ : Schwartz) (a b : ℝ) :
    IntervalIntegrable (heightWeakTestValue T Φ ψ) volume a b :=
  (continuous_heightWeakTestValue T Φ ψ).intervalIntegrable a b

theorem intervalIntegrable_heightWeakTestRHS (T : ℝ≥0) (Φ : C(TimeInterval T, H1))
    (ψ : Schwartz) (a b : ℝ) :
    IntervalIntegrable (heightWeakTestRHS T Φ ψ) volume a b :=
  (continuous_heightWeakTestRHS T Φ ψ).intervalIntegrable a b

theorem heightWeakTestValue_at (T : ℝ≥0) (Φ : C(TimeInterval T, H1))
    (ψ : Schwartz) (t : TimeInterval T) :
    heightWeakTestValue T Φ ψ (t : ℝ) = schwartzTestL2 ψ (h1ToL2 (Φ t)) :=
  congrArg (schwartzTestL2 ψ) (trajectoryExtend_of_mem T (heightValueTrajectory T Φ) (t : ℝ) t.property)

theorem heightWeakTestRHS_at (T : ℝ≥0) (Φ : C(TimeInterval T, H1))
    (ψ : Schwartz) (t : TimeInterval T) :
    heightWeakTestRHS T Φ ψ (t : ℝ) =
      schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (Φ t)) -
        schwartzTestL1 ψ (productL1 (h1D1 (Φ t)) (h1D1 (Φ t))) := by
  let a := trajectoryExtend T (heightValueTrajectory T Φ) (t : ℝ)
  let v := trajectoryExtend T (heightSlopeTrajectory T Φ) (t : ℝ)
  have ha : a = h1ToL2 (Φ t) :=
    trajectoryExtend_of_mem T (heightValueTrajectory T Φ) (t : ℝ) t.property
  have hv : v = h1D1 (Φ t) :=
    trajectoryExtend_of_mem T (heightSlopeTrajectory T Φ) (t : ℝ) t.property
  change schwartzTestL2 (schwartzLinear 0 ψ) a - schwartzTestL1 ψ (productL1 v v) = _
  rw [ha, hv]

theorem heightWeakTestValue_initial (T : ℝ≥0) (φ₀ : H1) (Φ : C(TimeInterval T, H1))
    (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) (ψ : Schwartz) :
    heightWeakTestValue T Φ ψ 0 = schwartzTestL2 ψ (h1ToL2 φ₀) := by
  change heightWeakTestValue T Φ ψ ((initialTime T : TimeInterval T) : ℝ) = _
  rw [heightWeakTestValue_at, height_initial_of_schwartzIntegral T φ₀ Φ hWP]

theorem heightWeakTestValue_terminal (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (ψ : Schwartz) :
    heightWeakTestValue T Φ ψ (T : ℝ) = schwartzTestL2 ψ (h1ToL2 (Φ (terminalTime T))) :=
  heightWeakTestValue_at T Φ ψ (terminalTime T)

theorem heightWeakTestValue_eq_integral (T : ℝ≥0) (φ₀ : H1) (Φ : C(TimeInterval T, H1))
    (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) (ψ : Schwartz) (t : TimeInterval T) :
    heightWeakTestValue T Φ ψ (t : ℝ) =
      schwartzTestL2 ψ (h1ToL2 φ₀) + ∫ s : ℝ in 0..(t : ℝ), heightWeakTestRHS T Φ ψ s := by
  rw [heightWeakTestValue_at]
  exact (sub_eq_iff_eq_add.mp (hWP ψ t)).trans (add_comm _ _)

theorem hasDerivAt_heightWeakTestValue (T : ℝ≥0) (φ₀ : H1) (Φ : C(TimeInterval T, H1))
    (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) (ψ : Schwartz)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 (T : ℝ)) :
    HasDerivAt (heightWeakTestValue T Φ ψ) (heightWeakTestRHS T Φ ψ r) r := by
  have hQ := continuous_heightWeakTestRHS T Φ ψ
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_heightWeakTestRHS T Φ ψ 0 r)
    (hQ.stronglyMeasurableAtFilter volume (𝓝 r)) hQ.continuousAt
  apply (hFTC.const_add (schwartzTestL2 ψ (h1ToL2 φ₀))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  exact heightWeakTestValue_eq_integral T φ₀ Φ hWP ψ ⟨s, hs.1.le, hs.2.le⟩

theorem intervalIntegrable_heightWeakTest_productDerivative (T : ℝ≥0) (Φ : C(TimeInterval T, H1))
    (ψ : Schwartz) (ζ ζ' : ℝ → ℂ)
    (hζ : ContinuousOn ζ (Set.Icc 0 (T : ℝ)))
    (hζ' : ContinuousOn ζ' (Set.Icc 0 (T : ℝ))) :
    IntervalIntegrable (fun s => ζ' s * heightWeakTestValue T Φ ψ s +
      ζ s * heightWeakTestRHS T Φ ψ s) volume 0 (T : ℝ) := by
  have hζ'Int := hζ'.intervalIntegrable_of_Icc (μ := volume) T.property
  have hζu : ContinuousOn ζ (Set.uIcc 0 (T : ℝ)) := Set.uIcc_of_le T.property ▸ hζ
  exact (hζ'Int.mul_continuousOn (continuous_heightWeakTestValue T Φ ψ).continuousOn).add
    ((intervalIntegrable_heightWeakTestRHS T Φ ψ 0 T).continuousOn_mul hζu)

theorem heightWeakTest_integrationByParts (T : ℝ≥0) (φ₀ : H1) (Φ : C(TimeInterval T, H1))
    (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) (ψ : Schwartz) (ζ ζ' : ℝ → ℂ)
    (hζ : ContinuousOn ζ (Set.Icc 0 (T : ℝ)))
    (hζ' : ContinuousOn ζ' (Set.Icc 0 (T : ℝ)))
    (hdζ : ∀ r ∈ Set.Ioo 0 (T : ℝ), HasDerivAt ζ (ζ' r) r) :
    (∫ s : ℝ in 0..(T : ℝ), ζ' s * heightWeakTestValue T Φ ψ s + ζ s * heightWeakTestRHS T Φ ψ s) =
      ζ (T : ℝ) * schwartzTestL2 ψ (h1ToL2 (Φ (terminalTime T))) -
        ζ 0 * schwartzTestL2 ψ (h1ToL2 φ₀) := by
  have hζu : ContinuousOn ζ (Set.uIcc 0 (T : ℝ)) := Set.uIcc_of_le T.property ▸ hζ
  have hleft : min (0 : ℝ) (T : ℝ) = 0 := min_eq_left T.property
  have hright : max (0 : ℝ) (T : ℝ) = (T : ℝ) := max_eq_right T.property
  have hinside {r : ℝ} (hr : r ∈ Set.Ioo (min 0 (T : ℝ)) (max 0 (T : ℝ))) :
      r ∈ Set.Ioo 0 (T : ℝ) := ⟨hleft ▸ hr.1, hright ▸ hr.2⟩
  have hIBP := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := (T : ℝ)) (u := ζ) (u' := ζ')
    (v := heightWeakTestValue T Φ ψ) (v' := heightWeakTestRHS T Φ ψ)
    hζu
    (continuous_heightWeakTestValue T Φ ψ).continuousOn
    (fun r hr => hdζ r (hinside hr))
    (fun r hr => hasDerivAt_heightWeakTestValue T φ₀ Φ hWP ψ r (hinside hr))
    (hζ'.intervalIntegrable_of_Icc T.property) (intervalIntegrable_heightWeakTestRHS T Φ ψ 0 T)
  simpa only [heightWeakTestValue_terminal, heightWeakTestValue_initial T φ₀ Φ hWP] using hIBP

theorem heightWeakTest_separated (T : ℝ≥0) (φ₀ : H1) (Φ : C(TimeInterval T, H1))
    (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) (ψ : Schwartz) (ζ ζ' : ℝ → ℂ)
    (hζ : ContinuousOn ζ (Set.Icc 0 (T : ℝ)))
    (hζ' : ContinuousOn ζ' (Set.Icc 0 (T : ℝ)))
    (hdζ : ∀ r ∈ Set.Ioo 0 (T : ℝ), HasDerivAt ζ (ζ' r) r)
    (hζ₀ : ζ 0 = 0) (hζT : ζ (T : ℝ) = 0) :
    (∫ s : ℝ in 0..(T : ℝ),
      let U := Φ (Set.projIcc 0 (T : ℝ) T.property s);
      -ζ' s * schwartzTestL2 ψ (h1ToL2 U) +
        ζ s * schwartzTestL2 (schwartzDerivative 2 ψ + schwartzDerivative 4 ψ) (h1ToL2 U) +
        ζ s * schwartzTestL1 ψ (productL1 (h1D1 U) (h1D1 U))) = 0 := by
  have hsymbol :
      schwartzLinear 0 ψ = -(schwartzDerivative 2 ψ + schwartzDerivative 4 ψ) := by
    simp only [schwartzLinear, Complex.ofReal_zero, neg_zero, zero_smul, zero_sub]
    abel
  have hlinear (a : L2) :
      schwartzTestL2 (schwartzLinear 0 ψ) a =
        -schwartzTestL2 (schwartzDerivative 2 ψ + schwartzDerivative 4 ψ) a := by
    rw [hsymbol]
    simp only [schwartzTestL2_apply_distribution, map_neg]
  have hIBP := heightWeakTest_integrationByParts T φ₀ Φ hWP ψ ζ ζ' hζ hζ' hdζ
  rw [hζ₀, hζT, zero_mul, zero_mul, sub_zero] at hIBP
  calc
    _ = ∫ s : ℝ in 0..(T : ℝ),
        -(ζ' s * heightWeakTestValue T Φ ψ s + ζ s * heightWeakTestRHS T Φ ψ s) := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [heightWeakTestValue, heightWeakTestRHS, hlinear]
      ring
    _ = 0 := by rw [intervalIntegral.integral_neg, hIBP, neg_zero]

end KS
