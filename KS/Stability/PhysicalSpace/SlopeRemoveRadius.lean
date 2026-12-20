import KS.Stability.PhysicalSpace.SlopeOuterSlice
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffTraces
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- Receiver endpoints are evaluated on the whole line when the outer
spatial cutoff is removed. -/
theorem slope_outer_trace (g : ℝ → ℝ) (hg : Integrable g volume) :
    let R := fun n : ℕ => (n : ℝ)+1
    Tendsto (fun n => ∫ x in -(3*R n)..3*R n, (physicalLinearizedHeightCutoff (R n) x)^2*g x)
      atTop (𝓝 (∫ x,g x)) := by
  intro R
  apply (physical_cutoff_trace g hg).congr
  intro n
  let χ := physicalLinearizedHeightCutoff (R n)
  have hR : 0 < R n := by dsimp [R]; positivity
  rw [intervalIntegral.integral_of_le (show -(3*R n) ≤ 3*R n by linarith)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have ht : 2*R n < |x| := by
    by_contra! h
    exact hx ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
  have hz : χ x = 0 := (physicalLinearizedHeightCutoff_geometry hR x).2.2.2 ht 0
  change (χ x)^2*g x=0
  rw [hz]; ring

/-- A fixed kernel's outer residual decays with R, even when its constant
depends on that kernel. -/
theorem remove_slope_outer_radius (g : ℝ → ℝ) (hg : Integrable g volume) (N H A : ℝ)
    (h : ∀ R : ℝ, 1 ≤ R → (∫ x in -(3*R)..3*R,(physicalLinearizedHeightCutoff R x)^2*g x) ≤ N+H*(A/R)) :
    (∫ x,g x) ≤ N := by
  let R := fun n : ℕ => (n : ℝ)+1
  have hr : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n => N+H*(A/R n)) atTop (𝓝 N) := by
    simpa [div_eq_mul_inv] using (((tendsto_inv_atTop_zero.comp hr).const_mul A).const_mul H).const_add N
  exact le_of_tendsto_of_tendsto (slope_outer_trace g hg) h0 (.of_forall fun n => h (R n) (le_add_of_nonneg_left (Nat.cast_nonneg n)))

end KS.Stability
