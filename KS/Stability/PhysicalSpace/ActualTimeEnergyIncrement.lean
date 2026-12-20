import KS.Stability.Estimates.ZeroExtendedTimePath
import KS.Stability.Estimates.PairedCurvatureIncrement
import KS.Stability.Estimates.EnergyTimeAveragePair
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem actual_time_energy_increments (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∃ F : Lp CellL2 2 (volume : Measure ℝ),
      let θ := projIcc 0 T.val T.property
      let Z := timeExtend W.curvature
      ∀ h : ℝ,∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T.val → r+h ∈ Ioc 0 T.val →
        ‖W.path (θ (r+h))‖^2-‖W.path (θ r)‖^2=
        inner ℝ (∫ t in r..(r+h),F t) (Z (r+h)+Z r) := by
  obtain ⟨F,_,hz,H⟩ := clamped_energy_time_profiles φ hφ s hs l d hd v e M f W
  let θ := projIcc 0 T.val T.property
  let Z := timeExtend W.curvature
  have hc : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T.val → W.path (θ r)=curvatureReconstruct (Z r) :=
    (ae_restrict_iff' measurableSet_Ioc).mp hz
  refine ⟨F,fun h => ?_⟩
  have shifted := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae hc
  filter_upwards [hc,shifted] with r hr hshift
  intro h₀ h₁
  have t₀ := mem_Icc_of_Ioc h₀
  have t₁ := mem_Icc_of_Ioc h₁
  have H0 := H ⟨r,t₀⟩
  have H1 := H ⟨r+h,t₁⟩
  have inc : cellResolventD2 (W.path (θ (r+h))-W.path (θ r))=∫ t in r..(r+h),F t := by
    change cellResolventD2 (W.path (projIcc 0 T.val T.property (r+h))-W.path (projIcc 0 T.val T.property r))=_
    rw [projIcc_of_mem T.property t₁,projIcc_of_mem T.property t₀]
    rw [← intervalIntegral.integral_interval_sub_left (L2_interval_integrable F 0 (r+h)) (L2_interval_integrable F 0 r),← H1,← H0,← map_sub]
    congr 1; abel
  exact (clamped_energy_increment _ _ _ _ (hr h₀) (hshift h₁)).trans (congrArg (fun z => inner ℝ z _) inc)
end KS.Stability