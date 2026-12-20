module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Scalar estimates for Tadmor's one-dimensional KS linear symbol

Source: E. Tadmor, SIAM J. Math. Anal. 17 (1986), pp. 884-893.
On p. 885, the weighted slope is `u = exp (-η * t) * ∂ₓφ` and the
linear Fourier symbol, in angular frequency, is `η - ξ^2 + ξ^4`.
The lower bound `η - 1/4` is used in Lemma 2.3 on p. 886.
The quartic coercive bound below is a derived input for the kernel estimates
of Section 3, not a claim to have proved Lemma 3.1.

The definitions are literal scalar formulas on real parameters. The decay
inequalities explicitly require nonnegative time. No Fourier operator,
function-space semigroup, kernel integral, or nonlinear PDE solution is
constructed in this module. Mathlib's Fourier frequency convention requires
substituting `ξ = 2 * Real.pi * ω` when connecting this angular-frequency symbol
to its Fourier API.
-/

public section

namespace KS

/-- Tadmor's weighted linear symbol (p. 885), in angular frequency. -/
@[expose] def linearSymbol (η ξ : ℝ) : ℝ := η - ξ ^ 2 + ξ ^ 4

/-- Completing the square isolates the exact real-line spectral threshold. -/
theorem linearSymbol_eq_sq (η ξ : ℝ) :
    linearSymbol η ξ = (ξ ^ 2 - 1 / 2) ^ 2 + η - 1 / 4 := by
  unfold linearSymbol
  ring

/-- The pointwise lower bound used in the energy estimate of Lemma 2.3. -/
theorem linearSymbol_lower_bound (η ξ : ℝ) :
    η - 1 / 4 ≤ linearSymbol η ξ := by
  rw [linearSymbol_eq_sq]
  nlinarith [sq_nonneg (ξ ^ 2 - 1 / 2)]

/-- A quartic lower bound with additional constant slack for smoothing estimates. -/
theorem linearSymbol_coercive (η ξ : ℝ) :
    η - 1 / 2 + ξ ^ 4 / 2 ≤ linearSymbol η ξ := by
  unfold linearSymbol
  nlinarith [sq_nonneg (ξ ^ 2 - 1)]

/-- The lower bound is attained at angular frequency `sqrt (1/2)`. -/
theorem linearSymbol_at_critical (η : ℝ) :
    linearSymbol η (Real.sqrt (1 / 2)) = η - 1 / 4 := by
  rw [linearSymbol_eq_sq, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- Weighting at or above `1/4` makes the scalar symbol nonnegative. -/
theorem linearSymbol_nonneg {η : ℝ} (hη : 1 / 4 ≤ η) (ξ : ℝ) :
    0 ≤ linearSymbol η ξ := by
  exact le_trans (sub_nonneg.mpr hη) (linearSymbol_lower_bound η ξ)

/-- The real scalar Fourier multiplier displayed on p. 885. -/
@[expose] noncomputable def linearMultiplier (η t ξ : ℝ) : ℝ :=
  Real.exp (-t * linearSymbol η ξ)

/-- Pointwise exponential bound; no function-space norm is asserted here. -/
theorem linearMultiplier_le (η ξ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearMultiplier η t ξ ≤ Real.exp (-(η - 1 / 4) * t) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (linearSymbol_lower_bound η ξ) ht]

/-- Initial value of the scalar multiplier. -/
theorem linearMultiplier_zero (η ξ : ℝ) : linearMultiplier η 0 ξ = 1 := by
  simp only [linearMultiplier, neg_zero, zero_mul, Real.exp_zero]

/-- Scalar multiplication law, prior to any operator-level semigroup construction. -/
theorem linearMultiplier_add (η s t ξ : ℝ) :
    linearMultiplier η (s + t) ξ =
      linearMultiplier η s ξ * linearMultiplier η t ξ := by
  simp only [linearMultiplier, neg_add, add_mul, Real.exp_add]

/-- The weighted multiplier is at most one at every nonnegative time. -/
theorem linearMultiplier_le_one {η t : ℝ} (hη : 1 / 4 ≤ η)
    (ht : 0 ≤ t) (ξ : ℝ) : linearMultiplier η t ξ ≤ 1 := by
  rw [linearMultiplier, ← Real.exp_zero, Real.exp_le_exp]
  nlinarith [mul_nonneg ht (linearSymbol_nonneg hη ξ)]

/-- Separation into a time growth factor and a quartic frequency decay factor. -/
theorem linearMultiplier_coercive_le (η ξ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearMultiplier η t ξ ≤
      Real.exp (-(η - 1 / 2) * t) * Real.exp (-t * ξ ^ 4 / 2) := by
  rw [linearMultiplier, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (linearSymbol_coercive η ξ) ht]

end KS
