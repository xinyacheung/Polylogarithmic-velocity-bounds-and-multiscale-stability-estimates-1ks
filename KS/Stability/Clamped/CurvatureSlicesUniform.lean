import KS.Stability.Clamped.CurvatureSlices

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- One null set for every C² spatial test and its second derivative. Taking
a countable dense subset of the graph of tests avoids an uncountable union
of exceptional time sets. -/
theorem clamped_curvature_slices_uniform_test
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T, ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g →
      ∀ (x y : CellL2),
      ((x : ℝ → ℝ) =ᵐ[cellMeasure] g) →
      ((y : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g) →
      inner ℝ (W.curvature r) x = inner ℝ (W.path (projIcc 0 T.val T.property r)) y := by
  classical
  let : SecondCountableTopology CellL2 := cell_second_countable
  let S : Set (CellL2 × CellL2) := {p | ∃ g : ℝ → ℝ,
    ContDiff ℝ 2 g ∧ ((p.1 : ℝ → ℝ) =ᵐ[cellMeasure] g) ∧
      ((p.2 : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g)}
  obtain ⟨D,hcount,hsub,hclosure⟩ := TopologicalSpace.exists_countable_dense_subset S
  let : Countable D := hcount.to_subtype
  have H (q : D) : ∀ᵐ r ∂timeMeasure T,
      inner ℝ (W.curvature r) q.val.1 =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) q.val.2 := by
    obtain ⟨g,hg,hx,hy⟩ := hsub q.property
    exact clamped_curvature_slice_test W g hg _ _ hx hy
  filter_upwards [ae_all_iff.mpr H] with r hr
  have hclosed : IsClosed {p : CellL2 × CellL2 |
      inner ℝ (W.curvature r) p.1 =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) p.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hall := hclosure.trans (closure_minimal (fun q hq => hr ⟨q,hq⟩) hclosed)
  intro g hg x y hx hy
  exact hall (show (x,y) ∈ S from ⟨g,hg,hx,hy⟩)

/-- The complete slice package: same path, same curvature, norm control,
both endpoint moments, and every spatial test on a common time-full set. -/
theorem clamped_curvature_slices_complete
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T,
      W.path (projIcc 0 T.val T.property r)=curvatureReconstruct (W.curvature r) ∧
      ‖W.path (projIcc 0 T.val T.property r)‖ ≤ ‖W.curvature r‖ ∧
      (∫ y in (0:ℝ)..1,(W.curvature r) y)=0 ∧
      (∫ y in (0:ℝ)..1,y*(W.curvature r) y)=0 ∧
      ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g → ∀ (x y : CellL2),
        ((x : ℝ → ℝ) =ᵐ[cellMeasure] g) →
        ((y : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g) →
        inner ℝ (W.curvature r) x = inner ℝ (W.path (projIcc 0 T.val T.property r)) y := by
  filter_upwards [clamped_curvature_slices W,clamped_curvature_slices_uniform_test W] with r hr ht
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,ht⟩

end KS.Stability
