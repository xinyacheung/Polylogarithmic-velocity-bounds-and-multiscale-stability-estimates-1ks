import KS.Stability.Clamped.PhysicalRightTrace
import KS.Stability.Clamped.ReverseGreen
import KS.Stability.Estimates.StrongWeakPairing
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem clamped_pair_traces (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) (V : ReverseClampedEvolution φ hφ s l d v e M g) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => inner ℝ (W.path (θ r)) (V.physicalPath (θ r))
    AEStronglyMeasurable E volume ∧ (∀ a b,IntervalIntegrable E volume a b) ∧
    (∀ a : ℝ,0≤a → a<T.val → ContinuousWithinAt E (Ioi a) a) ∧ ContinuousAt E T.val := by
  intro θ E
  obtain ⟨bf,cf,cf_eq⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  obtain ⟨br,cr,cr_eq⟩ := reverse_lower_coefficients φ hφ s hs l d hd v e
  obtain ⟨A,hA,hU⟩ := (physical_green_trace φ hφ s l d hd v e M f W bf cf cf_eq).bounded
  obtain ⟨B,hB,hV⟩ := (reverse_green_trace φ hφ s l d hd v e M g V br cr cr_eq).bounded
  have wu (q : CellL2) : Continuous (fun r => inner ℝ (W.path (θ r)) q) :=
    (W.weakContinuous q).comp continuous_projIcc
  have wv (q : CellL2) : Continuous (fun r => inner ℝ (V.physicalPath (θ r)) q) :=
    (V.physical_weakContinuous q).comp continuous_projIcc
  have hm : AEStronglyMeasurable E volume := by
    let : SecondCountableTopology CellL2 := cell_second_countable
    let : MeasurableSpace CellL2 := borel _
    let : BorelSpace CellL2 := ⟨rfl⟩
    exact ((measurable_of_weak_continuous _ wu).stronglyMeasurable.inner
      (measurable_of_weak_continuous _ wv).stronglyMeasurable).aestronglyMeasurable
  refine ⟨hm,fun a b => intervalIntegrable_iff.mpr (Measure.integrableOn_of_bounded
    (M := A*B) measure_Ioc_lt_top.ne hm (Eventually.of_forall fun r => ?_)),?_,?_⟩
  · exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul (hU _) (hV _) (norm_nonneg _) hA)
  · intro a ha hta
    apply strong_weak_pairing B (clamped_physical_right_trace φ hφ s hs l d hd v e M f W a ha hta)
    · intro q
      simpa only [real_inner_comm q] using ((wv q).tendsto a).mono_left (nhdsWithin_le_nhds (s := Ioi a))
    · exact Eventually.of_forall fun r => hV _
  · have K : ContinuousAt (fun r : ℝ => V.physicalPath (θ r)) T.val := by
      apply ContinuousAt.comp (g := V.physicalPath)
      · change ContinuousAt V.physicalPath (projIcc 0 T.val T.property T.val)
        rw [projIcc_of_mem T.property ⟨T.property,le_rfl⟩]
        exact V.physical_terminalContinuous
      · exact continuous_projIcc.continuousAt
    have H := strong_weak_pairing A K.tendsto (g := fun r => W.path (θ r))
      (y := W.path (θ T.val)) (fun q => by simpa only [real_inner_comm q] using (wu q).tendsto T.val)
      (Eventually.of_forall fun r => hU _)
    change Tendsto _ _ _
    have swap (r : ℝ) : inner ℝ (V.physicalPath (θ r)) (W.path (θ r))=inner ℝ (W.path (θ r)) (V.physicalPath (θ r)) := real_inner_comm _ _
    rw [swap T.val] at H
    exact H.congr swap
end KS.Stability