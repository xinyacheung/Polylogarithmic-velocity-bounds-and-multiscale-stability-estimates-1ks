module

public import KS.Energy.H2GrowthConstant
public import KS.Regularity.MildH2Regularity
public import KS.MildSolutions.GlobalMildSolution
public import KS.Stability.MildShortStability
public import KS.MildSolutions.Prefix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A physical H² bound for the same original global mild slope on each finite prefix -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

theorem norm_globalRestriction_globalSolution_le_exp (f : L2) (hf : star f = f) (T : ℝ≥0) :
    ‖globalRestriction T (globalSolution f hf)‖ ≤ Real.exp ((1 / 4 : ℝ) * (T : ℝ)) * ‖f‖ := by
  have h := norm_mild_le_finiteComparisonRadius T ‖f‖₊ f
    (globalRestriction T (globalSolution f hf)) le_rfl
    (globalSolution_isWeightedMildSolution f hf T) (real_globalRestriction_globalSolution f hf T)
  rw [finiteComparisonRadius_coe, coe_nnnorm] at h
  have htime : (T : ℝ) / 4 = (1 / 4 : ℝ) * (T : ℝ) := by ring
  simpa only [htime] using h

theorem mildH2Trajectory_globalSolution_prefix (U₀ : H2)
    (hf : star (h2ToL2 U₀) = h2ToL2 U₀) {b T : ℝ≥0} (hb : b ≤ T) :
    (mildH2Trajectory 0 T U₀ (globalRestriction T (globalSolution (h2ToL2 U₀) hf))).comp (prefixTime hb) =
      mildH2Trajectory 0 b U₀ (globalRestriction b (globalSolution (h2ToL2 U₀) hf)) := by
  let f := h2ToL2 U₀
  let G := globalSolution f hf
  apply ContinuousMap.ext
  intro s
  apply h2ToL2_injective
  change h2ToL2 (mildH2Trajectory 0 T U₀ (globalRestriction T G) (prefixTime hb s)) =
    h2ToL2 (mildH2Trajectory 0 b U₀ (globalRestriction b G) s)
  calc
    _ = globalRestriction T G (prefixTime hb s) :=
      h2ToL2_mildH2Trajectory 0 T U₀ (globalRestriction T G)
        (globalSolution_isWeightedMildSolution f hf T) (prefixTime hb s)
    _ = globalRestriction b G s := rfl
    _ = _ := (h2ToL2_mildH2Trajectory 0 b U₀ (globalRestriction b G)
      (globalSolution_isWeightedMildSolution f hf b) s).symm

theorem h2N2_globalSolution_le_exp_of_norm_le (R : ℝ≥0) (U₀ : H2)
    (hf : star (h2ToL2 U₀) = h2ToL2 U₀) (hR : ‖h2ToL2 U₀‖ ≤ (R : ℝ))
    (T : ℝ≥0) (t : TimeInterval T) :
    h2N2 (mildH2Trajectory 0 T U₀ (globalRestriction T (globalSolution (h2ToL2 U₀) hf)) t) ≤
      (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (t : ℝ)) * h2N2 U₀ := by
  let f := h2ToL2 U₀
  let G := globalSolution f hf
  let τ := timeNNReal t
  let u := globalRestriction τ G
  let N := h2N2 U₀
  let E := Real.exp ((1 / 4 : ℝ) * (τ : ℝ))
  let K := h2EndpointTimeBound 0 τ
  have hrN : ‖f‖ ≤ N := (norm_h2ToL2_le U₀).trans (norm_le_h2N2 U₀)
  have hrSq : ‖f‖ ^ 2 ≤ (R : ℝ) * N := by
    rw [pow_two]
    exact mul_le_mul hR hrN (norm_nonneg f) R.property
  have hU : ‖u‖ ≤ E * ‖f‖ := norm_globalRestriction_globalSolution_le_exp f hf τ
  have hUSq : ‖u‖ ^ 2 ≤ E ^ 2 * ((R : ℝ) * N) := by
    calc
      _ ≤ (E * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hU 2
      _ = E ^ 2 * ‖f‖ ^ 2 := mul_pow E ‖f‖ 2
      _ ≤ _ := mul_le_mul_of_nonneg_left hrSq (sq_nonneg E)
  have hτbound : h2N2 (mildH2Trajectory 0 τ U₀ u (terminalTime τ)) ≤ E * N + K * ‖u‖ ^ 2 := by
    have h := h2N2_mildH2Trajectory_le 0 τ U₀ u (terminalTime τ)
    rw [sub_zero, show ((terminalTime τ : TimeInterval τ) : ℝ) = (τ : ℝ) from rfl,
      show timeNNReal (terminalTime τ) = τ from Subtype.ext rfl] at h
    exact h
  have hτT : τ ≤ T := t.property.2
  have ht : prefixTime hτT (terminalTime τ) = t := Subtype.ext rfl
  have hprefix : mildH2Trajectory 0 T U₀ (globalRestriction T G) t =
      mildH2Trajectory 0 τ U₀ u (terminalTime τ) := by
    simpa only [ContinuousMap.comp_apply, ht] using
      congrArg (fun W : C(TimeInterval τ, H2) => W (terminalTime τ))
        (mildH2Trajectory_globalSolution_prefix U₀ hf hτT)
  change h2N2 (mildH2Trajectory 0 T U₀ (globalRestriction T G) t) ≤
    (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (τ : ℝ)) * N
  rw [hprefix]
  calc
    _ ≤ E * N + K * ‖u‖ ^ 2 := hτbound
    _ ≤ E * N + K * (E ^ 2 * ((R : ℝ) * N)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hUSq (h2EndpointTimeBound_nonneg 0 τ))
    _ = (E + K * E ^ 2 * (R : ℝ)) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h2Endpoint_growthFactor_le R τ) (h2N2_nonneg U₀)

theorem h2N2_globalSolution_le_exp (U₀ : H2) (hf : star (h2ToL2 U₀) = h2ToL2 U₀)
    (T : ℝ≥0) (t : TimeInterval T) :
    h2N2 (mildH2Trajectory 0 T U₀ (globalRestriction T (globalSolution (h2ToL2 U₀) hf)) t) ≤
      (5 / 4 : ℝ) * Real.exp (h2GrowthRate ‖h2ToL2 U₀‖₊ * (t : ℝ)) * h2N2 U₀ :=
  h2N2_globalSolution_le_exp_of_norm_le ‖h2ToL2 U₀‖₊ U₀ hf le_rfl T t

theorem h2N2_globalSolution_le_exp_endpoint_of_norm_le (R : ℝ≥0) (U₀ : H2)
    (hf : star (h2ToL2 U₀) = h2ToL2 U₀) (hR : ‖h2ToL2 U₀‖ ≤ (R : ℝ))
    (T : ℝ≥0) (t : TimeInterval T) :
    h2N2 (mildH2Trajectory 0 T U₀ (globalRestriction T (globalSolution (h2ToL2 U₀) hf)) t) ≤
      (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (T : ℝ)) * h2N2 U₀ := by
  have hrate : 0 ≤ h2GrowthRate R := zero_le_one.trans (one_le_h2GrowthRate R)
  have htime := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hrate)
  exact (h2N2_globalSolution_le_exp_of_norm_le R U₀ hf hR T t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime (by norm_num)) (h2N2_nonneg U₀))

end KS
