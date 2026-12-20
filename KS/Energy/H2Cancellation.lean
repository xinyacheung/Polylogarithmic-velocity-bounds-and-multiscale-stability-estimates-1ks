module

public import KS.Foundations.H2Product
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-! # Static nonlinear cancellation on the real line -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace KS

theorem h2Representative0_memLp_two (U : H2) :
    MemLp (h2Representative0 U : ℝ → ℂ) 2 volume :=
  (Lp.memLp (h2ToL2 U)).ae_eq (h2Representative0_ae U).symm

theorem h2Representative1_memLp_two (U : H2) :
    MemLp (h2Representative1 U : ℝ → ℂ) 2 volume :=
  (Lp.memLp (h2D1 U)).ae_eq (h2Representative1_ae U).symm

theorem integrable_h2Representative_cube (U : H2) :
    Integrable (fun x : ℝ => h2Representative0 U x ^ 3) volume := by
  have h := (h2Representative0_memLp_two U).integrable_mul (h2Representative0_memLp_two U)
  apply (h.mul_of_top_right ((h2Representative0 U).memLp_top (μ := volume))).congr
  exact Eventually.of_forall fun x => by
    simp only [Pi.mul_apply]
    ring

theorem integrable_h2Representative_square_mul_derivative (U : H2) :
    Integrable (fun x : ℝ => h2Representative0 U x ^ 2 * h2Representative1 U x) volume := by
  have h := (h2Representative0_memLp_two U).integrable_mul (h2Representative1_memLp_two U)
  apply (h.mul_of_top_left ((h2Representative0 U).memLp_top (μ := volume))).congr
  exact Eventually.of_forall fun x => by
    simp only [Pi.mul_apply]
    ring

theorem hasDerivAt_h2CubicPrimitive (U : H2) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (2 / 3 : ℂ) * h2Representative0 U y ^ 3)
      (2 * h2Representative0 U x ^ 2 * h2Representative1 U x) x := by
  convert ((hasDerivAt_h2Representative0 U x).pow 3).const_mul (2 / 3 : ℂ) using 1
  ring

theorem integral_h2CubicDerivative_eq_zero (U : H2) :
    (∫ x : ℝ, 2 * h2Representative0 U x ^ 2 * h2Representative1 U x) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_h2CubicPrimitive U)
    (by simpa only [mul_assoc] using
      (integrable_h2Representative_square_mul_derivative U).const_mul (2 : ℂ))
    ((integrable_h2Representative_cube U).const_mul (2 / 3 : ℂ))

theorem integral_h2ToL2_mul_h2D1_square_eq_zero (U : H2) :
    (∫ x : ℝ, h2ToL2 U x * h2D1 (h2Mul U U) x) = 0 := by
  rw [h2D1_h2Mul, ← integral_h2CubicDerivative_eq_zero U]
  apply integral_congr_ae
  filter_upwards [coeFn_h2Product1 U U, h2Representative0_ae U, h2Representative1_ae U]
    with x hp h0 h1
  rw [hp, h0, h1]
  ring

theorem inner_h2ToL2_h2D1_square_eq_zero (U : H2) (hreal : star (h2ToL2 U) = h2ToL2 U) :
    ⟪h2ToL2 U, h2D1 (h2Mul U U)⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def, ← integral_h2ToL2_mul_h2D1_square_eq_zero U]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star (h2ToL2 U)] with x hx
  rw [hreal] at hx
  have hconj : conj (h2ToL2 U x) = h2ToL2 U x := by
    simpa only [Pi.star_apply, Complex.star_def] using hx.symm
  rw [RCLike.inner_apply', hconj]

theorem re_inner_h2ToL2_h2D1_square_eq_zero (U : H2) (hreal : star (h2ToL2 U) = h2ToL2 U) :
    (⟪h2ToL2 U, h2D1 (h2Mul U U)⟫_ℂ).re = 0 := by
  rw [inner_h2ToL2_h2D1_square_eq_zero U hreal, Complex.zero_re]

end KS
