import KS.Stability.Clamped.PhysicalPairTraces
import KS.Stability.JointWalls.WallTransferContinuity
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
set_option maxHeartbeats 800000 in
private theorem apply_pair_curve {X Y Z K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (A : X × Y → Z) (hA : Continuous A) {L : Filter K}
    (t : K → X) (p : K → Y) (x : X) (y : Y) (ht : Tendsto t L (𝓝 x)) (hp : Tendsto p L (𝓝 y)) :
    Tendsto (fun r => A (t r,p r)) L (𝓝 (A (x,y))) :=
  (hA.tendsto (x,y)).comp (ht.prodMk_nhds hp)

set_option maxHeartbeats 600000 in
theorem nested_pair_traces (D : NestedWallFamily T) (C : CellL2 →L[ℝ] CellL2)
    (U V : ℝ → CellL2) (A B : ℝ) (hU : ∀ r,‖U r‖≤A) (hV : ∀ r,‖V r‖≤B)
    (wu : ∀ q,Continuous (fun r => inner ℝ (U r) q)) (wv : ∀ q,Continuous (fun r => inner ℝ (V r) q))
    (cu : ∀ a : ℝ,0≤a → a<T.val → ContinuousWithinAt U (Ioi a) a) (cv : ContinuousAt V T.val) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => inner ℝ (D.forward (θ r) (C (U r))) (V r)
    AEStronglyMeasurable E volume ∧ (∀ a b,IntervalIntegrable E volume a b) ∧
    (∀ a : ℝ,0≤a → a<T.val → ContinuousWithinAt E (Ioi a) a) ∧ ContinuousAt E T.val := by
  intro θ E
  have hθ : Continuous θ := continuous_projIcc
  have hm : AEStronglyMeasurable E volume := by
    let : SecondCountableTopology CellL2 := cell_second_countable
    let : MeasurableSpace CellL2 := borel _
    let : BorelSpace CellL2 := ⟨rfl⟩
    have hu := (measurable_of_weak_continuous U wu).stronglyMeasurable
    have hv := (measurable_of_weak_continuous V wv).stronglyMeasurable
    exact ((D.forward_joint.comp_stronglyMeasurable (hθ.stronglyMeasurable.prodMk
      (C.continuous.comp_stronglyMeasurable hu))).inner hv).aestronglyMeasurable
  refine ⟨hm,fun a b => intervalIntegrable_iff.mpr (Measure.integrableOn_of_bounded
    (M := (‖C‖*A)*B) measure_Ioc_lt_top.ne hm (Eventually.of_forall fun r => ?_)),?_,?_⟩
  · have hC := (D.forward_bound (θ r) (C (U r))).trans ((C.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hU r) (norm_nonneg _)))
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul hC (hV r) (norm_nonneg _) ((norm_nonneg _).trans hC))
  · intro a ha ht
    have hS : ContinuousWithinAt (fun r => D.forward (θ r) (C (U r))) (Ioi a) a :=
      apply_pair_curve (fun p : TimeInterval T × CellL2 => D.forward p.1 p.2)
        D.forward_joint θ (fun r => C (U r)) (θ a) (C (U a))
        (hθ.continuousWithinAt) ((C.continuous.tendsto (U a)).comp (cu a ha ht))
    apply strong_weak_pairing B hS _ (Eventually.of_forall hV)
    intro q; simpa only [real_inner_comm q] using ((wv q).tendsto a).mono_left (nhdsWithin_le_nhds (s := Ioi a))
  · let Q := fun r => (ContinuousLinearMap.adjoint C) (D.reverse (θ r) (V r))
    have rev := apply_pair_curve (fun p : TimeInterval T × CellL2 => D.reverse p.1 p.2)
      D.reverse_joint θ V (θ T.val) (V T.val) (hθ.tendsto T.val) cv.tendsto
    have cq : ContinuousAt Q T.val := ((ContinuousLinearMap.adjoint C).continuous.tendsto _).comp rev
    have H := strong_weak_pairing A cq.tendsto (g := U) (y := U T.val)
      (fun q => by simpa only [real_inner_comm q] using (wu q).tendsto T.val) (Eventually.of_forall hU)
    have eqn (r : ℝ) : inner ℝ (Q r) (U r)=E r := by
      change inner ℝ ((ContinuousLinearMap.adjoint C) ((ContinuousLinearMap.adjoint (D.forward (θ r))) (V r))) (U r)=_
      rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
      exact real_inner_comm _ _
    rw [eqn T.val] at H
    exact H.congr eqn
end KS.Stability