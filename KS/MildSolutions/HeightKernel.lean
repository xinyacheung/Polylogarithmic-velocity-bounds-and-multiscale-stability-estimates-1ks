module

public import KS.Semigroup.EndpointContinuity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import KS.Semigroup.EndpointSemigroup
import KS.Semigroup.L2DerivativeContinuity
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.NormNum

/-! # The positive-time zero-order endpoint and its integrable time bound -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

/-- Joint strong continuity of the zero-order endpoint on positive time and L¹ data. -/
theorem continuous_endpoint0_zero_apply :
    Continuous (fun p : PositiveTime × L1 => endpoint0 0 p.1.val p.1.property p.2) := by
  let endpoint (s : PositiveTime) : L1 →L[ℂ] L2 := endpoint0 0 s.val s.property
  change Continuous (fun p : PositiveTime × L1 => endpoint p.1 p.2)
  apply continuous_iff_continuousAt.mpr
  intro p
  let a : PositiveTime := ⟨p.1.val / 2, half_pos p.1.property⟩
  let time : PositiveTime × L1 → ℝ := fun q => (q.1.val : ℝ)
  let lag : PositiveTime × L1 → ℝ≥0 := fun q => Real.toNNReal (time q - (a.val : ℝ))
  have htime : Continuous time :=
    NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_fst)
  have hlag : Continuous lag := continuous_real_toNNReal.comp (htime.sub continuous_const)
  have hdata : Continuous (fun q : PositiveTime × L1 => endpoint a q.2) :=
    (endpoint a).continuous.comp continuous_snd
  have hargs : Continuous (fun q : PositiveTime × L1 => (lag q, endpoint a q.2)) :=
    hlag.prodMk hdata
  have hlocal := (continuous_evolution_joint 0).comp hargs
  dsimp only [Function.comp_def] at hlocal
  have hagree : (fun q : PositiveTime × L1 => evolution 0 (lag q) (endpoint a q.2)) =ᶠ[𝓝 p]
      (fun q => endpoint q.1 q.2) := by
    have hnear : (a.val : ℝ) < time p := show a.val < p.1.val from half_lt_self p.1.property
    filter_upwards [(htime.tendsto p).eventually (eventually_gt_nhds hnear)] with q hq
    have hsplit : lag q + a.val = q.1.val := by
      apply Subtype.ext
      change (lag q : ℝ) + (a.val : ℝ) = time q
      rw [show (lag q : ℝ) = time q - (a.val : ℝ) from
        Real.coe_toNNReal _ (sub_nonneg.mpr hq.le), sub_add_cancel]
    let shifted : PositiveTime := ⟨lag q + a.val, add_pos_of_nonneg_of_pos zero_le a.property⟩
    have hshifted : shifted = q.1 := Subtype.ext hsplit
    change evolution 0 (lag q) (endpoint a q.2) = endpoint q.1 q.2
    rw [← hshifted]
    exact evolution_endpoint0 0 (lag q) a.val a.property q.2
  exact hlocal.continuousAt.congr hagree

theorem continuous_endpoint0_zero_real_apply :
    Continuous (fun p : {r : ℝ // 0 < r} × L1 =>
      endpoint0 0 (positiveTimeOfReal p.1).val (positiveTimeOfReal p.1).property p.2) := by
  have htime : Continuous (fun p : {r : ℝ // 0 < r} × L1 => positiveTimeOfReal p.1) :=
    continuous_positiveTimeOfReal.comp continuous_fst
  have hargs : Continuous (fun p : {r : ℝ // 0 < r} × L1 => (positiveTimeOfReal p.1, p.2)) :=
    htime.prodMk continuous_snd
  simpa only [Function.comp_def] using continuous_endpoint0_zero_apply.comp hargs

theorem intervalIntegrable_heightSingularPower (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 8 : ℝ))) volume a b :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem integral_heightSingularPower (t : ℝ≥0) :
    (∫ r : ℝ in 0..(t : ℝ), r ^ (-(1 / 8 : ℝ))) = (8 / 7 : ℝ) * (t : ℝ) ^ (7 / 8 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 8 : ℝ)))]
  norm_num [div_eq_mul_inv, mul_comm]

/-- The integrated zero-order endpoint bound on a closed time interval. -/
def heightDuhamelBound (T : ℝ≥0) : ℝ :=
  (8 / 7 : ℝ) * smoothingConstant0 * Real.exp ((1 / 2 : ℝ) * (T : ℝ)) *
    (T : ℝ) ^ (7 / 8 : ℝ)

theorem heightDuhamelBound_nonneg (T : ℝ≥0) : 0 ≤ heightDuhamelBound T :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) smoothingConstant0_pos.le)
    (Real.exp_nonneg _)) (Real.rpow_nonneg (x := (T : ℝ)) T.property _)

theorem heightDuhamelBound_zero : heightDuhamelBound 0 = 0 := by
  norm_num [heightDuhamelBound]

end KS
