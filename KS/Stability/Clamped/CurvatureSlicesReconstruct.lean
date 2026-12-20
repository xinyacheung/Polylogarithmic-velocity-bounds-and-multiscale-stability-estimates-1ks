import KS.Stability.Clamped.CurvatureSlicesTest
import KS.Stability.Clamped.Separable
import KS.Stability.Clamped.Resolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- The bounded reconstruction obtained from the second derivative of the
clamped Green operator. On zero-moment curvature this is the double primitive. -/
noncomputable def curvatureReconstruct : CellL2 →L[ℝ] CellL2 :=
  ContinuousLinearMap.adjoint cellResolventD2

theorem clamped_curvature_green_test
    (W : ClampedEvolution φ hφ s l d v e M f) (q : C(ℝ,ℝ)) :
    ∀ᵐ r ∂timeMeasure T,
      inner ℝ (curvatureReconstruct (W.curvature r)) (cellRestrict q) =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) (cellRestrict q) := by
  obtain ⟨hg,_,_,_,_,hg4⟩ := clamped_green_inverse q.continuous
  have hg2 : ContDiff ℝ 2 (iteratedDeriv 2 (cellGreen q)) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (show ContDiff ℝ 2 (deriv (deriv (cellGreen q))) from hg.deriv'.deriv')
  have eqn : iteratedDeriv 2 (iteratedDeriv 2 (cellGreen q))=q := by
    exact Eq.trans (by simp only [iteratedDeriv_succ,iteratedDeriv_zero] :
      iteratedDeriv 2 (iteratedDeriv 2 (cellGreen q))=iteratedDeriv 4 (cellGreen q)) hg4
  have hx : (cellResolventD2 (cellRestrict q) : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (cellGreen q) := by
    rw [resolvent_on_continuous]
    exact green_jet_rep 2 _ q
  have hy : (cellRestrict q : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (iteratedDeriv 2 (cellGreen q)) := by
    rw [eqn]; exact cell_restrict_ae q
  have H := clamped_curvature_slice_test W _ hg2 _ _ hx hy
  filter_upwards [H] with r hr
  exact (ContinuousLinearMap.adjoint_inner_left cellResolventD2 _ _).trans hr

/-- One common null set gives the actual Hilbert-space reconstruction, not
just an identity for each separately fixed test. -/
theorem clamped_curvature_reconstruction
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T,
      curvatureReconstruct (W.curvature r) =
        W.path (projIcc 0 T.val T.property r) := by
  classical
  let : SecondCountableTopology CellL2 := cell_second_countable
  obtain ⟨S,hS,hcount,hdense⟩ := cell_restrict_dense.exists_countable_dense_subset
  let : Countable S := hcount.to_subtype
  have H (q : S) : ∀ᵐ r ∂timeMeasure T,
      inner ℝ (curvatureReconstruct (W.curvature r)) q.val =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) q.val := by
    obtain ⟨g,hg⟩ := hS q.property
    rw [← hg]
    exact clamped_curvature_green_test W g
  filter_upwards [ae_all_iff.mpr H] with r hr
  apply ext_inner_right ℝ
  intro q
  exact hdense.denseRange_val.induction_on q (isClosed_eq (by fun_prop) (by fun_prop)) hr

end KS.Stability
