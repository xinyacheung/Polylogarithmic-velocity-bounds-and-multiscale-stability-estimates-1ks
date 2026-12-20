import KS.Stability.PhysicalSpace.WindowFlow
import KS.Stability.PhysicalSpace.WindowMass

open MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- On every finite window starting at positive physical time the real
primitive has a unique bounded continuation from real L² initial values
into continuous physical L² paths. -/
theorem unique_physical_l2_flow (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) :
    ∃! U : realL2Space →L[ℝ] C(TimeInterval T,L2),
      (∀ (a : HeightData) (P : C(TimeInterval T,H1)), IsPhysicalLinearizedHeight φ hφ s T a P →
        ∀ t, U (realHeightTrace a) t = h1ToL2 (P t)) ∧
      (∀ f, U f (initialTime T) = f.val) ∧ (∀ f t, star (U f t) = U f t) := by
  obtain ⟨C,hC⟩ := finite_window_physical_mass φ hφ s T hs
  obtain ⟨U,hu,_⟩ := actual_window_extension φ hφ s T C (fun a => hC a)
  have hc (t : TimeInterval T) : Continuous (fun f => U f t) :=
    (continuous_eval_const t).comp U.continuous
  refine ⟨U,⟨hu,?_,?_⟩,?_⟩
  · intro f
    refine dense_real_height_trace.induction_on f
      (isClosed_eq (hc _) continuous_subtype_val) ?_
    intro a
    have H := chosenFlow_spec φ hφ s T a
    rw [hu a _ H,H.1]
    rfl
  · intro f t
    refine dense_real_height_trace.induction_on f
      (isClosed_eq ((conjugationL2.continuous.congr conjugationL2_apply).comp (hc t)) (hc t)) ?_
    intro a
    have H := chosenFlow_spec φ hφ s T a
    rw [hu a _ H]
    exact H.2.1 _
  · intro V hV
    apply ContinuousLinearMap.ext
    intro f
    refine dense_real_height_trace.induction_on f (isClosed_eq V.continuous U.continuous) ?_
    intro a
    ext t : 1
    have H := chosenFlow_spec φ hφ s T a
    exact (hV.1 a _ H t).trans (hu a _ H t).symm

end KS.Stability