import KS.Stability.Estimates.InteriorEnergyBalance
import KS.Stability.Clamped.PhysicalRightTrace
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem clamped_physical_interior_energy (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∃ F : Lp CellL2 2 (volume : Measure ℝ),
      let θ := projIcc 0 T.val T.property
      let Z := timeExtend W.curvature
      ∀ a b : ℝ,0≤a → a≤b → b<T.val →
      ‖W.path (θ b)‖^2-‖W.path (θ a)‖^2=∫ r in a..b,inner ℝ (F r) ((Z+Z) r) := by
  let : SecondCountableTopology CellL2 := cell_second_countable
  let θ := projIcc 0 T.val T.property
  let E := fun r : ℝ => ‖W.path (θ r)‖^2
  obtain ⟨b,c,hc⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  have H := physical_green_trace φ hφ s l d hd v e M f W b c hc
  obtain ⟨B,hB,bnd⟩ := H.bounded
  have hm : AEStronglyMeasurable E volume := by
    let : MeasurableSpace CellL2 := borel _
    let : BorelSpace CellL2 := ⟨rfl⟩
    exact ((measurable_of_weak_continuous (fun r => W.path (θ r))
      (fun q => (W.weakContinuous q).comp continuous_projIcc)).norm.pow_const 2).aestronglyMeasurable
  have hi (a b : ℝ) : IntervalIntegrable E volume a b := by
    apply intervalIntegrable_iff.mpr
    apply Measure.integrableOn_of_bounded (M := B^2) (μ := (volume : Measure ℝ)) (s := uIoc a b) measure_Ioc_lt_top.ne hm
    exact Eventually.of_forall fun r => by
      change ‖‖W.path (θ r)‖^2‖ ≤ B^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (bnd _) 2
  obtain ⟨F,hF⟩ := actual_time_energy_increments φ hφ s hs l d hd v e M f W
  refine ⟨F,fun a b ha hab hb => ?_⟩
  apply interior_energy_balance E F (timeExtend W.curvature) T.val a b ha hab hb hm hi
  · exact (clamped_physical_right_trace φ hφ s hs l d hd v e M f W a ha (hab.trans_lt hb)).norm.pow 2
  · exact (clamped_physical_right_trace φ hφ s hs l d hd v e M f W b (ha.trans hab) hb).norm.pow 2
  · exact hF
end KS.Stability