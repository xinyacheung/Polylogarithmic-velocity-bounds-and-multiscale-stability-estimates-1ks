import KS.Stability.Estimates.PairedTimeFormLimits
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Fixed physical slab. The two test curvatures belong to the receiving
reference domains. This identity retains the moving-wall term exactly. -/
theorem paired_path_slab_increment (T : ℝ)
    (U V : ℝ → CellL2) (M : ℝ → CellL2 →L[ℝ] CellL2)
    (F G P Q : Lp CellL2 2 (volume : Measure ℝ))
    (hU : ∀ t u : ℝ,t ∈ Icc 0 T → u ∈ Icc 0 T → t ≤ u →
      cellResolventD2 (U u-U t)=∫ z in t..u,F z)
    (hV : ∀ t u : ℝ,t ∈ Icc 0 T → u ∈ Icc 0 T → t ≤ u →
      cellResolventD2 (V u-V t)=-(∫ z in t..u,G z))
    (hp : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T → M r (U r)=curvatureReconstruct (P r))
    (hq : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T →
      (ContinuousLinearMap.adjoint (M r)) (V r)=curvatureReconstruct (Q r))
    (h : ℝ) (hh : 0≤h) :
    ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T → r+h ∈ Ioc 0 T →
    inner ℝ (M (r+h) (U (r+h))) (V (r+h))-inner ℝ (M r (U r)) (V r)=
      inner ℝ (∫ z in r..(r+h),F z) (Q (r+h))-
      inner ℝ (∫ z in r..(r+h),G z) (P r)+inner ℝ ((M (r+h)-M r) (U r)) (V (r+h)) := by
  have shift := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae hq
  filter_upwards [hp,shift] with r hP hQ
  intro hr hs
  have K := paired_curvature_increment (M r) (M (r+h)) (U r) (U (r+h)) (V r) (V (r+h))
    (P r) (Q (r+h)) (hP hr) (hQ hs)
  rw [hU _ _ (mem_Icc_of_Ioc hr) (mem_Icc_of_Ioc hs) (le_add_of_nonneg_right hh),
    hV _ _ (mem_Icc_of_Ioc hr) (mem_Icc_of_Ioc hs) (le_add_of_nonneg_right hh),inner_neg_left] at K
  simpa only [sub_eq_add_neg] using K
end KS.Stability