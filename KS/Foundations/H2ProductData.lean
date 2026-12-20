module

public import KS.Foundations.H2Representatives
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic.Ring

/-! # Bounded multiplication and the three L² terms of the H² product rule -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BoundedContinuousFunction

namespace KS

def boundedContinuousMulL2Linear : (ℝ →ᵇ ℂ) →ₗ[ℂ] L2 →L[ℂ] L2 :=
  LinearMap.mk
    ⟨fun a => boundedL2Multiplier a (a.memLp_top (μ := volume)), by
      intro a b
      apply ContinuousLinearMap.ext
      intro f
      apply Lp.ext
      filter_upwards [coeFn_boundedL2Multiplier (a + b) ((a + b).memLp_top (μ := volume)) f,
        coeFn_boundedL2Multiplier a (a.memLp_top (μ := volume)) f,
        coeFn_boundedL2Multiplier b (b.memLp_top (μ := volume)) f,
        Lp.coeFn_add (boundedL2Multiplier a (a.memLp_top (μ := volume)) f)
          (boundedL2Multiplier b (b.memLp_top (μ := volume)) f)] with x hab ha hb hsum
      have hab' : boundedL2Multiplier (a + b : ℝ →ᵇ ℂ) ((a + b).memLp_top (μ := volume)) f x =
          (a x + b x) * f x := hab
      simp only [add_apply, hab', hsum, Pi.add_apply, ha, hb, add_mul]⟩
    (by
      intro c a
      apply ContinuousLinearMap.ext
      intro f
      apply Lp.ext
      filter_upwards [coeFn_boundedL2Multiplier (c • a) ((c • a).memLp_top (μ := volume)) f,
        coeFn_boundedL2Multiplier a (a.memLp_top (μ := volume)) f,
        Lp.coeFn_smul c (boundedL2Multiplier a (a.memLp_top (μ := volume)) f)] with x hca ha hs
      have hca' : boundedL2Multiplier (c • a : ℝ →ᵇ ℂ) ((c • a).memLp_top (μ := volume)) f x =
          (c * a x) * f x := hca
      simp only [RingHom.id_apply, smul_apply, hca', hs, Pi.smul_apply, ha, smul_eq_mul, mul_assoc])

theorem norm_boundedContinuousMulL2Linear_apply_le (a : ℝ →ᵇ ℂ) (f : L2) :
    ‖boundedContinuousMulL2Linear a f‖ ≤ ‖a‖ * ‖f‖ :=
  norm_boundedL2Multiplier_apply_le _ _ _ a.norm_coe_le_norm f

def boundedContinuousMulL2 : (ℝ →ᵇ ℂ) →L[ℂ] L2 →L[ℂ] L2 :=
  boundedContinuousMulL2Linear.mkContinuous 1 fun a =>
    (boundedContinuousMulL2Linear a).opNorm_le_bound (norm_nonneg a)
      (norm_boundedContinuousMulL2Linear_apply_le a) |>.trans_eq (one_mul ‖a‖).symm

theorem coeFn_boundedContinuousMulL2 (a : ℝ →ᵇ ℂ) (f : L2) :
    boundedContinuousMulL2 a f =ᵐ[volume] fun x => a x * f x :=
  coeFn_boundedL2Multiplier a (a.memLp_top (μ := volume)) f

theorem norm_boundedContinuousMulL2_apply_le (a : ℝ →ᵇ ℂ) (f : L2) :
    ‖boundedContinuousMulL2 a f‖ ≤ ‖a‖ * ‖f‖ :=
  norm_boundedContinuousMulL2Linear_apply_le a f

def h2Product0 : H2 →L[ℂ] H2 →L[ℂ] L2 :=
  boundedContinuousMulL2.bilinearComp h2Representative0 h2ToL2

def h2Product1 : H2 →L[ℂ] H2 →L[ℂ] L2 :=
  boundedContinuousMulL2.bilinearComp h2Representative1 h2ToL2 +
    boundedContinuousMulL2.bilinearComp h2Representative0 h2D1

def h2Product2 : H2 →L[ℂ] H2 →L[ℂ] L2 :=
  boundedContinuousMulL2.flip.bilinearComp h2D2 h2Representative0 +
    (2 : ℂ) • boundedContinuousMulL2.bilinearComp h2Representative1 h2D1 +
    boundedContinuousMulL2.bilinearComp h2Representative0 h2D2

theorem h2Product0_apply (U V : H2) :
    h2Product0 U V = boundedContinuousMulL2 (h2Representative0 U) (h2ToL2 V) := rfl

theorem h2Product1_apply (U V : H2) :
    h2Product1 U V = boundedContinuousMulL2 (h2Representative1 U) (h2ToL2 V) +
      boundedContinuousMulL2 (h2Representative0 U) (h2D1 V) := rfl

theorem h2Product2_apply (U V : H2) :
    h2Product2 U V = boundedContinuousMulL2 (h2Representative0 V) (h2D2 U) +
      (2 : ℂ) • boundedContinuousMulL2 (h2Representative1 U) (h2D1 V) +
      boundedContinuousMulL2 (h2Representative0 U) (h2D2 V) := rfl

theorem coeFn_h2Product0 (U V : H2) :
    h2Product0 U V =ᵐ[volume] fun x => h2ToL2 U x * h2ToL2 V x := by
  rw [h2Product0_apply]
  filter_upwards [coeFn_boundedContinuousMulL2 (h2Representative0 U) (h2ToL2 V),
    h2Representative0_ae U] with x hm hU
  rw [hm, hU]

theorem coeFn_h2Product1 (U V : H2) :
    h2Product1 U V =ᵐ[volume] fun x =>
      h2D1 U x * h2ToL2 V x + h2ToL2 U x * h2D1 V x := by
  rw [h2Product1_apply]
  filter_upwards [Lp.coeFn_add (boundedContinuousMulL2 (h2Representative1 U) (h2ToL2 V))
      (boundedContinuousMulL2 (h2Representative0 U) (h2D1 V)),
    coeFn_boundedContinuousMulL2 (h2Representative1 U) (h2ToL2 V),
    coeFn_boundedContinuousMulL2 (h2Representative0 U) (h2D1 V),
    h2Representative1_ae U, h2Representative0_ae U] with x hsum hleft hright h1 h0
  simp only [hsum, Pi.add_apply, hleft, hright, h1, h0]

theorem coeFn_h2Product2 (U V : H2) :
    h2Product2 U V =ᵐ[volume] fun x =>
      h2D2 U x * h2ToL2 V x + 2 * h2D1 U x * h2D1 V x + h2ToL2 U x * h2D2 V x := by
  let a := boundedContinuousMulL2 (h2Representative0 V) (h2D2 U)
  let b := boundedContinuousMulL2 (h2Representative1 U) (h2D1 V)
  let d := boundedContinuousMulL2 (h2Representative0 U) (h2D2 V)
  rw [h2Product2_apply]
  change a + (2 : ℂ) • b + d =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (a + (2 : ℂ) • b) d, Lp.coeFn_add a ((2 : ℂ) • b),
    Lp.coeFn_smul (2 : ℂ) b, coeFn_boundedContinuousMulL2 (h2Representative0 V) (h2D2 U),
    coeFn_boundedContinuousMulL2 (h2Representative1 U) (h2D1 V),
    coeFn_boundedContinuousMulL2 (h2Representative0 U) (h2D2 V),
    h2Representative0_ae V, h2Representative1_ae U, h2Representative0_ae U]
    with x hout hin hs ha hb hd hV hU1 hU0
  have ha' : a x = h2Representative0 V x * h2D2 U x := ha
  have hb' : b x = h2Representative1 U x * h2D1 V x := hb
  have hd' : d x = h2Representative0 U x * h2D2 V x := hd
  simp only [hout, hin, hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha', hb', hd', hV, hU1, hU0,
    mul_assoc, mul_comm]

theorem coeFn_h2Product0_eq_productL1 (U V : H2) :
    (h2Product0 U V : ℝ → ℂ) =ᵐ[volume] productL1 (h2ToL2 U) (h2ToL2 V) :=
  (coeFn_h2Product0 U V).trans (coeFn_productL1 (h2ToL2 U) (h2ToL2 V)).symm

theorem norm_h2Product0_le (U V : H2) :
    ‖h2Product0 U V‖ ≤ h2RepresentativeConstant0 * ‖U‖ * ‖V‖ := by
  rw [h2Product0_apply]
  exact (norm_boundedContinuousMulL2_apply_le _ _).trans
    (mul_le_mul (norm_h2Representative0_le U) (norm_h2ToL2_le V) (norm_nonneg _)
      (mul_nonneg (norm_nonneg h2RhoL2) (norm_nonneg U)))

theorem norm_h2Product1_le (U V : H2) :
    ‖h2Product1 U V‖ ≤
      (h2RepresentativeConstant1 + physicalFrequencyScale * h2RepresentativeConstant0) * ‖U‖ * ‖V‖ := by
  rw [h2Product1_apply]
  have h₁ := (norm_boundedContinuousMulL2_apply_le (h2Representative1 U) (h2ToL2 V)).trans
    (mul_le_mul (norm_h2Representative1_le U) (norm_h2ToL2_le V) (norm_nonneg _)
      (mul_nonneg (norm_nonneg h2Q1L2) (norm_nonneg U)))
  have h₂ := (norm_boundedContinuousMulL2_apply_le (h2Representative0 U) (h2D1 V)).trans
    (mul_le_mul (norm_h2Representative0_le U) (norm_h2D1_le V) (norm_nonneg _)
      (mul_nonneg (norm_nonneg h2RhoL2) (norm_nonneg U)))
  simpa only [add_mul, mul_assoc, mul_comm, mul_left_comm] using
    (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem norm_h2Product2_le (U V : H2) :
    ‖h2Product2 U V‖ ≤
      (2 * physicalFrequencyScale ^ 2 * h2RepresentativeConstant0 +
        2 * physicalFrequencyScale * h2RepresentativeConstant1) * ‖U‖ * ‖V‖ := by
  rw [h2Product2_apply]
  have h₀ := (norm_boundedContinuousMulL2_apply_le (h2Representative0 V) (h2D2 U)).trans
    (mul_le_mul (norm_h2Representative0_le V) (norm_h2D2_le U) (norm_nonneg _)
      (mul_nonneg (norm_nonneg h2RhoL2) (norm_nonneg V)))
  have h₁ := (norm_boundedContinuousMulL2_apply_le (h2Representative1 U) (h2D1 V)).trans
    (mul_le_mul (norm_h2Representative1_le U) (norm_h2D1_le V) (norm_nonneg _)
      (mul_nonneg (norm_nonneg h2Q1L2) (norm_nonneg U)))
  have h₂ := (norm_boundedContinuousMulL2_apply_le (h2Representative0 U) (h2D2 V)).trans
    (mul_le_mul (norm_h2Representative0_le U) (norm_h2D2_le V) (norm_nonneg _)
      (mul_nonneg (norm_nonneg h2RhoL2) (norm_nonneg U)))
  have hmiddle : ‖(2 : ℂ) • boundedContinuousMulL2 (h2Representative1 U) (h2D1 V)‖ ≤
      2 * (h2RepresentativeConstant1 * ‖U‖ * (physicalFrequencyScale * ‖V‖)) := by
    rw [norm_smul, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left h₁ zero_le_two
  calc
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add h₀ hmiddle) h₂
    _ = _ := by ring

end KS
