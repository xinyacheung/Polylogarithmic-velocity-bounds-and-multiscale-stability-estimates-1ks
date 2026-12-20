module

public import KS.Regularity.MildHigherRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical Green pairings and the linear energy bound on the real line -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal InnerProductSpace ComplexConjugate

namespace KS

theorem inner_h2ToL2_h2D2 (U V : H2) :
    ⟪h2ToL2 U, h2D2 V⟫_ℂ = -⟪h2D1 U, h2D1 V⟫_ℂ := by
  rw [← fourierL2.inner_map_map (h2ToL2 U) (h2D2 V),
    ← fourierL2.inner_map_map (h2D1 U) (h2D1 V), eq_neg_iff_add_eq_zero]
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_add
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (fourierL2 (h2ToL2 U)) (fourierL2 (h2D2 V)))
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (fourierL2 (h2D1 U)) (fourierL2 (h2D1 V)))]
  calc
    _ = ∫ ω : ℝ, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [coeFn_fourierL2_h2D1 U, coeFn_fourierL2_h2D2_from_D1 V] with ω h₁ h₂
      simp only [h₁, h₂, RCLike.inner_apply', map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    _ = 0 := integral_zero _ _

theorem re_inner_h2ToL2_h2D2 (U : H2) :
    (⟪h2ToL2 U, h2D2 U⟫_ℂ).re = -‖h2D1 U‖ ^ 2 := by
  rw [inner_h2ToL2_h2D2, Complex.neg_re]
  exact congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) (h2D1 U))

theorem inner_h2ToL2_h2D2_eq_inner_h2D2_h2ToL2 (U V : H2) :
    ⟪h2ToL2 U, h2D2 V⟫_ℂ = ⟪h2D2 U, h2ToL2 V⟫_ℂ := by
  calc
    ⟪h2ToL2 U, h2D2 V⟫_ℂ = -⟪h2D1 U, h2D1 V⟫_ℂ := inner_h2ToL2_h2D2 U V
    _ = conj (-⟪h2D1 V, h2D1 U⟫_ℂ) := by rw [map_neg, inner_conj_symm]
    _ = conj ⟪h2ToL2 V, h2D2 U⟫_ℂ := by rw [inner_h2ToL2_h2D2]
    _ = ⟪h2D2 U, h2ToL2 V⟫_ℂ := inner_conj_symm _ _

theorem re_inner_mildD4Trajectory (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t : Set.Icc (b : ℝ) (T : ℝ)) :
    (⟪u (includeTimeIntervalFrom b T t), mildD4Trajectory η b T hb hbT f u t⟫_ℂ).re =
      ‖h2D2 (mildH2TrajectoryFrom η b T hb f u t)‖ ^ 2 := by
  rw [← h2ToL2_mildH2TrajectoryFrom η b T hb f u hu]
  change (⟪h2ToL2 (mildH2TrajectoryFrom η b T hb f u t),
    h2D2 (mildD2H2Trajectory η b T hb hbT f u t)⟫_ℂ).re = _
  rw [inner_h2ToL2_h2D2_eq_inner_h2D2_h2ToL2, h2ToL2_mildD2H2Trajectory η b T hb hbT f u hu]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem h2_linearEnergy_le (U : H2) :
    ‖h2D1 U‖ ^ 2 - ‖h2D2 U‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖h2ToL2 U‖ ^ 2 := by
  have hpair : RCLike.re ⟪h2ToL2 U, h2D2 U⟫_ℂ = -‖h2D1 U‖ ^ 2 :=
    re_inner_h2ToL2_h2D2 U
  have h := sq_nonneg ‖h2D2 U + (1 / 2 : ℝ) • h2ToL2 U‖
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right_eq_smul, RCLike.smul_re,
    inner_re_symm (𝕜 := ℂ) (h2D2 U) (h2ToL2 U), hpair, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  nlinarith only [h]

end KS
