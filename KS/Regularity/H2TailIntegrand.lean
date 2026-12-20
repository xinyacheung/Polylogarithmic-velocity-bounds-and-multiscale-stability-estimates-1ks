module

public import KS.Semigroup.H2DerivativeSmoothing
public import KS.Regularity.H2DuhamelIntegrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The weighted H² kernel for continuous L² input on a finite tail interval -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

namespace KS

def h2TailInputExtend {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) : C(ℝ, L2) :=
  ⟨g ∘ Set.projIcc (a : ℝ) (T : ℝ) haT, g.continuous.comp continuous_projIcc⟩

theorem h2TailInputExtend_of_mem {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (s : ℝ)
    (hs : s ∈ Set.Icc (a : ℝ) (T : ℝ)) :
    h2TailInputExtend haT g s = g ⟨s, hs⟩ :=
  congrArg g (Set.projIcc_of_mem (a := (a : ℝ)) (b := (T : ℝ)) haT hs)

def h2TailPositiveLag (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : ℝ) (r : {r : ℝ // 0 < r}) : H2 :=
  Real.exp (η * (t - r.val)) •
    evolutionD1ToH2 η (positiveTimeOfReal r).val (positiveTimeOfReal r).property
      (h2TailInputExtend haT g (t - r.val))

set_option maxHeartbeats 600000 in
theorem continuous_h2TailPositiveLag (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) :
    Continuous (fun p : ℝ × {r : ℝ // 0 < r} => h2TailPositiveLag η haT g p.1 p.2) := by
  have hs : Continuous (fun p : ℝ × {r : ℝ // 0 < r} => p.1 - p.2.val) :=
    continuous_fst.sub (continuous_subtype_val.comp continuous_snd)
  have hweight : Continuous (fun p : ℝ × {r : ℝ // 0 < r} =>
      Real.exp (η * (p.1 - p.2.val))) := (continuous_const.mul hs).rexp
  have hlag : Continuous (fun p : ℝ × {r : ℝ // 0 < r} =>
      positiveTimeOfReal p.2) := continuous_positiveTimeOfReal.comp continuous_snd
  have hdata : Continuous (fun p : ℝ × {r : ℝ // 0 < r} =>
      h2TailInputExtend haT g (p.1 - p.2.val)) := (h2TailInputExtend haT g).continuous.comp hs
  have hargs : Continuous (fun p : ℝ × {r : ℝ // 0 < r} =>
      (positiveTimeOfReal p.2, h2TailInputExtend haT g (p.1 - p.2.val))) := hlag.prodMk hdata
  have hkernel := (continuous_evolutionD1ToH2_joint η).comp hargs
  unfold h2TailPositiveLag
  exact hweight.smul hkernel

def h2TailLagBase (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t r : ℝ) : H2 :=
  if hr : 0 < r then h2TailPositiveLag η haT g t ⟨r, hr⟩ else 0

theorem h2TailLagBase_of_pos (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t r : ℝ) (hr : 0 < r) :
    h2TailLagBase η haT g t r = h2TailPositiveLag η haT g t ⟨r, hr⟩ :=
  dite_eq_left hr

theorem h2TailLagBase_of_nonpos (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t r : ℝ) (hr : r ≤ 0) :
    h2TailLagBase η haT g t r = 0 :=
  dite_eq_right (not_lt.mpr hr)

theorem stronglyMeasurable_h2TailLagBase (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : ℝ) :
    StronglyMeasurable (h2TailLagBase η haT g t) :=
  ((continuous_h2TailPositiveLag η haT g).comp
    (continuous_const.prodMk continuous_id)).stronglyMeasurable.dite
      stronglyMeasurable_const measurableSet_Ioi

def h2TailSingularKernel (r : ℝ) : ℝ :=
  2 * r ^ (-(1 / 4 : ℝ)) + 8 * r ^ (-(3 / 4 : ℝ))

theorem h2TailSingularKernel_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ h2TailSingularKernel r :=
  add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr _))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hr _))

theorem intervalIntegrable_h2TailSingularKernel (a b : ℝ) :
    IntervalIntegrable h2TailSingularKernel volume a b := by
  have h₁ : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 4 : ℝ))) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h₃ : IntervalIntegrable (fun r : ℝ => r ^ (-(3 / 4 : ℝ))) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact (h₁.const_mul 2).add (h₃.const_mul 8)

theorem integral_h2TailSingularKernel (ℓ : ℝ) :
    (∫ r : ℝ in 0..ℓ, h2TailSingularKernel r) =
      (8 / 3 : ℝ) * ℓ ^ (3 / 4 : ℝ) + 32 * ℓ ^ (1 / 4 : ℝ) := by
  have h₁ : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 4 : ℝ))) volume 0 ℓ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h₃ : IntervalIntegrable (fun r : ℝ => r ^ (-(3 / 4 : ℝ))) volume 0 ℓ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  change (∫ r : ℝ in 0..ℓ, 2 * r ^ (-(1 / 4 : ℝ)) + 8 * r ^ (-(3 / 4 : ℝ))) = _
  rw [intervalIntegral.integral_add (h₁.const_mul 2) (h₃.const_mul 8),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ)))]
  norm_num [div_eq_mul_inv]
  ring

def h2TailExponent (η : ℝ) (a T : ℝ≥0) : ℝ :=
  |η| * (T : ℝ) + |1 / 2 - η| * ((T : ℝ) - (a : ℝ))

def h2TailMajorant (η : ℝ) {a T : ℝ≥0} (g : C(Set.Icc (a : ℝ) (T : ℝ), L2))
    (r : ℝ) : ℝ :=
  Real.exp (h2TailExponent η a T) * h2TailSingularKernel r * ‖g‖

theorem h2TailMajorant_nonneg (η : ℝ) {a T : ℝ≥0}
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ h2TailMajorant η g r :=
  mul_nonneg (mul_nonneg (Real.exp_nonneg _) (h2TailSingularKernel_nonneg r hr)) (norm_nonneg g)

theorem intervalIntegrable_h2TailMajorant (η : ℝ) {a T : ℝ≥0}
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (b c : ℝ) :
    IntervalIntegrable (h2TailMajorant η g) volume b c :=
  ((intervalIntegrable_h2TailSingularKernel b c).const_mul _).mul_const _

theorem h2N2_h2TailPositiveLag_le (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (g : C(Set.Icc (a : ℝ) (T : ℝ), L2)) (t : Set.Icc (a : ℝ) (T : ℝ))
    (r : {r : ℝ // 0 < r}) (hr : r.val ≤ (t : ℝ) - (a : ℝ)) :
    h2N2 (h2TailPositiveLag η haT g (t : ℝ) r) ≤ h2TailMajorant η g r.val := by
  let s : ℝ := (t : ℝ) - r.val
  let input := h2TailInputExtend haT g s
  have hs₀ : 0 ≤ s := a.property.trans (by
    dsimp [s]
    linarith only [hr])
  have hsT : s ≤ (T : ℝ) := (sub_le_self _ r.property.le).trans t.property.2
  have hrT : r.val ≤ (T : ℝ) - (a : ℝ) := hr.trans (sub_le_sub_right t.property.2 _)
  have hg : ‖input‖ ≤ ‖g‖ := g.norm_coe_le_norm _
  have hexp : Real.exp (η * s + (1 / 2 - η) * r.val) ≤ Real.exp (h2TailExponent η a T) :=
    Real.exp_le_exp.mpr (add_le_add
      ((mul_le_mul_of_nonneg_right (le_abs_self η) hs₀).trans
        (mul_le_mul_of_nonneg_left hsT (abs_nonneg η)))
      ((mul_le_mul_of_nonneg_right (le_abs_self (1 / 2 - η)) r.property.le).trans
        (mul_le_mul_of_nonneg_left hrT (abs_nonneg _))))
  have hkernel := h2TailSingularKernel_nonneg r.val r.property.le
  calc
    h2N2 (h2TailPositiveLag η haT g (t : ℝ) r)
        ≤ Real.exp (η * s) *
          (Real.exp ((1 / 2 - η) * r.val) * h2TailSingularKernel r.val * ‖input‖) := by
      rw [h2TailPositiveLag, h2N2_smul_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (h2N2_evolutionD1ToH2_le η (positiveTimeOfReal r).val (positiveTimeOfReal r).property input)
        (Real.exp_nonneg _)
    _ = Real.exp (η * s + (1 / 2 - η) * r.val) * h2TailSingularKernel r.val * ‖input‖ := by
      rw [Real.exp_add]
      ring
    _ ≤ h2TailMajorant η g r.val := mul_le_mul (mul_le_mul_of_nonneg_right hexp hkernel) hg
      (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) hkernel)

end KS
