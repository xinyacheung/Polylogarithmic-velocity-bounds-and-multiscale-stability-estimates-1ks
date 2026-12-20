import KS.Stability.Localization.FourthMollification
import Mathlib.Analysis.Calculus.BumpFunction.Normed
open Set MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology
namespace KS.Stability
/-- Each physical translation radius has a smooth probability kernel
strictly inside the positive shift band. The width and the derivative
bounds are chosen before the approximating sequence. -/
theorem local_smooth_band_kernel (r : ℝ) (hr : 0<r) :
    ∃ (k : ℝ → ℝ) (π : Measure ℝ) (D : ℝ),IsProbabilityMeasure π ∧ 0≤D ∧
    ContDiff ℝ 4 k ∧ (∀ x,0≤k x) ∧ Function.support k⊆Ioo r (2*r) ∧
    (∀ᵐ h ∂π,h∈Ioo r (2*r)) ∧ (∀ f : ℝ → ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) ∧
    ∀ i≤4,∀ x∈Icc (-2*r) (3*r), |iteratedDeriv i k x|≤D := by
  let c := 3*r/2
  let b : ContDiffBump c := ⟨r/8,r/4,by positivity,by linarith⟩
  let k := b.normed volume
  let g := fun x => ENNReal.ofReal (k x)
  let π := volume.withDensity g
  have meas : Measurable g := ENNReal.measurable_ofReal.comp b.continuous_normed.measurable
  have supp : Function.support k⊆Ioo r (2*r) := by
    rw [show Function.support k=Metric.ball c b.rOut from b.support_normed_eq]
    intro x h
    change dist x c<r/4 at h
    rw [Real.dist_eq,abs_lt] at h; dsimp only [c] at h; constructor <;> linarith
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (f:=fun x : ℝ => ∑ i ∈ Finset.range 5, |iteratedDeriv i k x|)
    (K:=Icc (-2*r) (3*r)) (by
      apply continuousOn_finsetSum
      intro i hi
      have smooth : ContDiff ℝ (⊤ : ℕ∞) k := b.contDiff_normed
      exact ((smooth.continuous_iteratedDeriv i (by simp)).abs).continuousOn)
  refine ⟨k,π,max 0 C,?_,le_max_left ..,b.contDiff_normed,b.nonneg_normed,supp,?_,?_,?_⟩
  · constructor
    change volume.withDensity g univ=1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (Eventually.of_forall b.nonneg_normed),b.integral_normed]
    norm_num
  · apply (ae_withDensity_iff meas).2
    exact Eventually.of_forall fun x hx => supp (show k x≠0 by intro h; exact hx (by simp [g,h]))
  · intro f
    rw [integral_withDensity_eq_integral_toReal_smul meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
    simp only [g,smul_eq_mul]
    congr 1; funext x; rw [ENNReal.toReal_ofReal (show 0≤k x from b.nonneg_normed x)]
  · intro i hi x hx
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (hC ⟨x,hx,rfl⟩)
    exact Finset.single_le_sum (f:=fun j => |iteratedDeriv j k x|) (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
end KS.Stability



