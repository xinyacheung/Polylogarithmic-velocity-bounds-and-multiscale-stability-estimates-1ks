import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedH1
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory
open scoped NNReal

namespace KS.Stability

/-- The noncommutation of a spatial cutoff with the fourth- and
second-order linear terms and the physical drift. -/
noncomputable def linearizedHeightCutoffSource (χ V U : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * deriv χ x * iteratedDeriv 3 V x +
    6 * iteratedDeriv 2 χ x * iteratedDeriv 2 V x +
    (4 * iteratedDeriv 3 χ x + 2 * deriv χ x) * deriv V x +
    (iteratedDeriv 4 χ x + iteratedDeriv 2 χ x + U x * deriv χ x) * V x

theorem linearizedHeightCutoffSource_eq (χ V U : ℝ → ℝ)
    (hχ : ContDiff ℝ 4 χ) (hV : ContDiff ℝ 4 V) (x : ℝ) :
    let W := fun x => χ x * V x
    χ x * (-iteratedDeriv 4 V x - iteratedDeriv 2 V x - U x * deriv V x) =
      -iteratedDeriv 4 W x - iteratedDeriv 2 W x - U x * deriv W x +
        linearizedHeightCutoffSource χ V U x := by
  dsimp only
  have hc₂ : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have hv₂ : ContDiff ℝ 2 V := hV.of_le (by norm_num)
  rw [iteratedDeriv_fun_mul hχ.contDiffAt hV.contDiffAt,
    iteratedDeriv_fun_mul hc₂.contDiffAt hv₂.contDiffAt,
    ((hχ.differentiable (by norm_num) x).hasDerivAt.fun_mul
      (hV.differentiable (by norm_num) x).hasDerivAt).deriv]
  simp only [linearizedHeightCutoffSource, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose, Nat.reduceSub, Nat.cast_one, iteratedDeriv_zero,
    iteratedDeriv_one, zero_add, one_mul]
  ring


end KS.Stability
