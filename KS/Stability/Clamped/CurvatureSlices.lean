import KS.Stability.Clamped.CurvatureSlicesReconstruct

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

theorem curvature_reconstruct_bound (z : CellL2) :
    ‖curvatureReconstruct z‖ ≤ ‖z‖ := by
  have hr : ‖cellResolventD2‖ ≤ 1 := cellResolventD2.opNorm_le_bound
    zero_le_one (fun x => by simpa only [one_mul] using (resolvent_jets x).2.2)
  have hk : ‖curvatureReconstruct‖ ≤ 1 := by
    simpa [curvatureReconstruct] using hr
  exact (curvatureReconstruct.le_opNorm z).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (norm_nonneg z))

/-- Both moments vanish for the same actual curvature. These are ordinary
Lebesgue integrals of its L² representative on the reference cell. -/
theorem clamped_curvature_two_moments
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T,
      (∫ y in (0:ℝ)..1,(W.curvature r) y)=0 ∧
      (∫ y in (0:ℝ)..1,y*(W.curvature r) y)=0 := by
  let c : C(ℝ,ℝ) := ⟨fun _ => 1,continuous_const⟩
  let a : C(ℝ,ℝ) := ⟨fun y => y,continuous_id⟩
  have h0 : ((0:CellL2) : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 (fun _ : ℝ => (1:ℝ)) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 cellMeasure] with y hy
    simpa [iteratedDeriv_const] using hy
  have h1 : ((0:CellL2) : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 (fun y : ℝ => y) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 cellMeasure] with y hy
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using hy
  have H0 := clamped_curvature_slice_test W _ contDiff_const _ 0 (cell_restrict_ae c) h0
  have H1 := clamped_curvature_slice_test W _ contDiff_id _ 0 (cell_restrict_ae a) h1
  filter_upwards [H0,H1] with r hr hs
  have e0 := cell_inner_from_reps (x := W.curvature r) EventuallyEq.rfl (cell_restrict_ae c).symm
  have e1 := cell_inner_from_reps (x := W.curvature r) EventuallyEq.rfl (cell_restrict_ae a).symm
  rw [inner_zero_right,e0] at hr
  rw [inner_zero_right,e1] at hs
  exact ⟨by simpa only [c,ContinuousMap.coe_mk,mul_one] using hr,
    by simpa only [a,ContinuousMap.coe_mk,mul_comm] using hs⟩

/-- Reconstruction and both endpoint moments hold outside a single time-null
set for the given weak evolution and its originally supplied curvature. -/
theorem clamped_curvature_slices
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T,
      W.path (projIcc 0 T.val T.property r)=curvatureReconstruct (W.curvature r) ∧
      ‖W.path (projIcc 0 T.val T.property r)‖ ≤ ‖W.curvature r‖ ∧
      (∫ y in (0:ℝ)..1,(W.curvature r) y)=0 ∧
      (∫ y in (0:ℝ)..1,y*(W.curvature r) y)=0 := by
  filter_upwards [clamped_curvature_reconstruction W,clamped_curvature_two_moments W] with r hr hm
  exact ⟨hr.symm,hr ▸ curvature_reconstruct_bound (W.curvature r),hm⟩

end KS.Stability
