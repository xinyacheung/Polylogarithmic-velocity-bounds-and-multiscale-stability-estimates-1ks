import KS.Stability.Clamped.GreenGenerator
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set MeasureTheory
open scoped NNReal ContDiff Topology

namespace KS.Stability
variable {T : ℝ≥0}

theorem green_generator_dissipation_at
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (b c : C(TimeInterval T, CellCoeffs))
    (t : TimeInterval T) (x : CellL2) :
    2 * inner ℝ x ((ContinuousLinearMap.adjoint (greenGenerator d hd b c t)) x) ≤
      ((d t)^4 * ((d t)⁻¹^2 + ‖b t‖ + ‖c t‖)^2) *
        inner ℝ x (cellResolvent x) := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  change 2 * inner ℝ ((-(d t)⁻¹^4) • x + greenLower d hd b c t x) x ≤ _
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← resolvent_symmetric x x, ← resolvent_energy x x, real_inner_self_eq_norm_sq]
  have hl := (real_inner_le_norm (greenLower d hd b c t x) x).trans
    (mul_le_mul_of_nonneg_right (green_lower_bound d hd b c t x) (norm_nonneg x))
  nlinarith only [hl,
    (by
      have hy := two_mul_le_add_mul_sq (a := ‖x‖)
        (b := ((d t)⁻¹^2 + ‖b t‖ + ‖c t‖) * ‖cellResolventD2 x‖)
        (pow_pos (inv_pos.mpr (hd t)) 4)
      simpa only [inv_pow, inv_inv, mul_pow] using hy :
      2 * ‖x‖ * (((d t)⁻¹^2 + ‖b t‖ + ‖c t‖) * ‖cellResolventD2 x‖) ≤
        (d t)⁻¹^4 * ‖x‖^2 + (d t)^4 *
          (((d t)⁻¹^2 + ‖b t‖ + ‖c t‖)^2 * ‖cellResolventD2 x‖^2)),
    mul_nonneg (le_of_lt (pow_pos (inv_pos.mpr (hd t)) 4)) (sq_nonneg ‖x‖)]

/-- A continuous coefficient on the same closed time interval. -/
noncomputable def greenDissipationRate
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (b c : C(TimeInterval T, CellCoeffs)) : C(TimeInterval T, ℝ) :=
  ⟨fun t => (d t)^4 * ((d t)⁻¹^2 + ‖b t‖ + ‖c t‖)^2,
    (d.continuous.pow 4).mul
      (((((d.continuous.inv₀ (fun t => (hd t).ne')).pow 2).add
        b.continuous.norm).add c.continuous.norm).pow 2)⟩

/-- One nonnegative constant controls every time and every vector, for these
same width and lower-order coefficient paths. No evolution is assumed. -/
theorem green_generator_dissipation
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (b c : C(TimeInterval T, CellCoeffs)) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (t : TimeInterval T) (x : CellL2),
      2 * inner ℝ x ((ContinuousLinearMap.adjoint (greenGenerator d hd b c t)) x) ≤
        k * inner ℝ x (cellResolvent x) :=
  ⟨‖greenDissipationRate d hd b c‖, norm_nonneg _, fun t x =>
    (green_generator_dissipation_at d hd b c t x).trans
      (mul_le_mul_of_nonneg_right ((greenDissipationRate d hd b c).apply_le_norm t)
        ((real_inner_self_nonneg (x := cellResolventD2 x)).trans_eq
          ((resolvent_energy x x).trans (resolvent_symmetric x x))))⟩


end KS.Stability
