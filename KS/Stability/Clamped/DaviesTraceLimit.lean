import KS.Stability.PhysicalSpace.WindowFlow
import KS.Stability.PhysicalSpace.WindowSchur

open Set MeasureTheory Filter
open scoped Topology NNReal
namespace KS.Stability

/-- Bounded conjugating weights pass through dense physical traces before
any sharp cell restriction; the approximating H¹ data can leak out of
the source cell. -/
theorem weighted_l2_trace_limit {T : ℝ≥0}
    (U : realL2Space →L[ℝ] C(TimeInterval T,L2))
    (W Z : L2 →L[ℝ] L2) (t : TimeInterval T) (D : ℝ)
    (h : ∀ a, ‖W (U (realHeightTrace a) t)‖ ≤ D*‖Z (h1ToL2 a.val)‖) :
    ∀ f : realL2Space, ‖W (U f t)‖ ≤ D*‖Z f.val‖ := by
  intro f
  refine dense_real_height_trace.induction_on f
    (isClosed_le (W.continuous.comp ((continuous_eval_const t).comp U.continuous)).norm
      (continuous_const.mul (Z.continuous.comp continuous_subtype_val).norm)) h

/-- The receiving cell may be different from the source cell. Lower and
upper bounds for the actual weights are paid only on the indicated cells. -/
theorem weighted_to_cell_bound {T : ℝ≥0} (U : realL2Space →L[ℝ] C(TimeInterval T,L2))
    (W Z : L2 →L[ℝ] L2) (t : TimeInterval T) (D A B : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (h : ∀ a, ‖W (U (realHeightTrace a) t)‖ ≤ D*‖Z (h1ToL2 a.val)‖)
    (S J : Set ℝ) (hs : MeasurableSet S)
    (hrecv : ∀ p : L2, ‖blockProjection S hs p‖ ≤ A*‖W p‖)
    (hsrc : ∀ f : realL2Space, (∀ᵐ x ∂volume, x ∉ J → f.val x = 0) → ‖Z f.val‖ ≤ B*‖f‖)
    (f : realL2Space) (hf : ∀ᵐ x ∂volume, x ∉ J → f.val x = 0) :
    ‖blockProjection S hs (U f t)‖ ≤ (A*D*B)*‖f‖ := by
  calc
    _ ≤ A*‖W (U f t)‖ := hrecv _
    _ ≤ A*(D*‖Z f.val‖) := mul_le_mul_of_nonneg_left (weighted_l2_trace_limit U W Z t D h f) hA
    _ ≤ A*(D*(B*‖f‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsrc f hf) hD) hA
    _ = _ := by ring

end KS.Stability