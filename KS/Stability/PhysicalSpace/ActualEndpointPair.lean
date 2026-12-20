import KS.Stability.Clamped.PhysicalPairTraces
import KS.Stability.Estimates.PairedTerminalTrace
import KS.Stability.Estimates.ChronologicalReverseJet
import KS.Stability.Estimates.ZeroTracePhysicalBilinear
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
/-- Consume the actual time increments and the same-window equality of force
densities. At the final time only the reverse state needs a strong trace. -/
theorem actual_endpoint_pair (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) (V : ReverseClampedEvolution φ hφ s l d v e M g)
    (F G : Lp CellL2 2 (volume : Measure ℝ))
    (hf : ∀ t u : TimeInterval T,cellResolventD2 (W.path u-W.path t)=∫ z in t.val..u.val,F z)
    (hg : ∀ t u : TimeInterval T,cellResolventD2 (V.physicalPath u-V.physicalPath t)=-(∫ z in t.val..u.val,G z))
    (hcancel : ∀ᵐ r ∂timeMeasure T,
      inner ℝ (F r) (timeReflection T.val (timeExtend V.ageCurvature) r)=
      inner ℝ (G r) (timeExtend W.curvature r)) :
    inner ℝ (W.path ⟨T.val,T.property,le_rfl⟩) g=inner ℝ f (V.physicalPath ⟨0,le_rfl,T.property⟩) := by
  let θ := projIcc 0 T.val T.property
  let U := fun r => W.path (θ r)
  let Y := fun r => V.physicalPath (θ r)
  let E := fun r => inner ℝ (U r) (Y r)
  let Z := timeExtend W.curvature
  let Q := timeReflection T.val (timeExtend V.ageCurvature)
  obtain ⟨hm,hI,hr,ht⟩ := clamped_pair_traces φ hφ s hs l d hd v e M f g W V
  have hp : ∀ᵐ r ∂timeMeasure T,U r=curvatureReconstruct (Z r) := by
    filter_upwards [clamped_curvature_zero_trace_jet W,time_extend_restrict W.curvature] with r hj he
    change Z r=_ at he
    rw [he]; exact (zero_jet_reconstruction hj).symm
  have hq : ∀ᵐ r ∂timeMeasure T,Y r=curvatureReconstruct (Q r) :=
    (chronological_reverse_jet V).mono fun _ hj => (zero_jet_reconstruction hj).symm
  have result : E T.val=E 0 := by
    apply constant_pair_terminal _ T.property _ ht
    intro b hb
    apply same_wall_pair_balance T.val U Y F G Z Q _ _
      ((ae_restrict_iff' measurableSet_Ioc).mp hp) ((ae_restrict_iff' measurableSet_Ioc).mp hq)
      ((ae_restrict_iff' measurableSet_Ioc).mp hcancel) 0 b le_rfl hb.1 hb.2 hm hI
      (hr 0 le_rfl (hb.1.trans_lt hb.2)) (hr b hb.1 hb.2)
    · intro t u ht hu _
      dsimp only [U,θ]
      rw [projIcc_of_mem T.property ht,projIcc_of_mem T.property hu]
      exact hf ⟨t,ht⟩ ⟨u,hu⟩
    · intro t u ht hu _
      dsimp only [Y,θ]
      rw [projIcc_of_mem T.property ht,projIcc_of_mem T.property hu]
      exact hg ⟨t,ht⟩ ⟨u,hu⟩
  simp only [E,U,Y,θ,projIcc_of_mem T.property (show T.val ∈ Icc (0:ℝ) T.val from ⟨T.property,le_rfl⟩),
    projIcc_of_mem T.property (show (0:ℝ) ∈ Icc 0 T.val from ⟨le_rfl,T.property⟩)] at result
  exact (congrArg (fun y => inner ℝ (W.path ⟨T.val,T.property,le_rfl⟩) y) V.physical_terminal.symm).trans
    (result.trans (congrArg (fun x => inner ℝ x (V.physicalPath ⟨0,le_rfl,T.property⟩)) W.initial))
end KS.Stability