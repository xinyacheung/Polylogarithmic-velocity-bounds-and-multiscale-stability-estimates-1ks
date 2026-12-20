import KS.Stability.Clamped.AdjointCurve
import KS.Stability.Clamped.Approximation
import KS.Stability.Clamped.Unweighted
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}
noncomputable abbrev timeMeasure (T : ℝ≥0) : Measure ℝ := volume.restrict (Ioc (0:ℝ) T.val)
noncomputable abbrev TimeL2 (T : ℝ≥0) := Lp CellL2 2 (timeMeasure T)
local instance : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure]⟩

noncomputable def timeLift (G : C(TimeInterval T,CellL2)) : TimeL2 T :=
  let θ := projIcc 0 T.val T.property
  let h : MemLp (fun r => G (θ r)) 2 (timeMeasure T) := MemLp.of_bound
    ((G.continuous.comp continuous_projIcc).aestronglyMeasurable) ‖G‖
      (Eventually.of_forall fun r => G.norm_coe_le_norm (θ r))
  h.toLp _

theorem time_lift_ae (G : C(TimeInterval T,CellL2)) :
    timeLift G =ᵐ[timeMeasure T] fun r => G (projIcc 0 T.val T.property r) :=
  by unfold timeLift; exact MemLp.coeFn_toLp _

theorem time_inner (F G : C(TimeInterval T,CellL2)) :
    inner ℝ (timeLift F) (timeLift G) = ∫ r in (0:ℝ)..T.val,
      inner ℝ (F (projIcc 0 T.val T.property r)) (G (projIcc 0 T.val T.property r)) := by
  rw [MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le T.property]
  apply integral_congr_ae
  filter_upwards [time_lift_ae F,time_lift_ae G] with r hr hs
  rw [hr,hs]

theorem cell_curvature_curve (P : PhysicalSection T)
    (hX : ∀ i,Continuous (fun t : TimeInterval T => P.X t.val i)) :
    ∃ V : C(TimeInterval T,CellL2),∀ t : TimeInterval T,
      (V t : ℝ → ℝ) =ᵐ[cellMeasure] fun y => ∑ i,P.X t.val i*iteratedDeriv 2 (P.b i) y := by
  let F : TimeInterval T × ℝ → ℝ := fun p => ∑ i,P.X p.1.val i*iteratedDeriv 2 (P.b i) p.2
  have H : Continuous F := continuous_finsetSum _ (fun i _ => ((hX i).comp continuous_fst).mul
    (((P.rep i).1.continuous_iteratedDeriv' 2).comp continuous_snd))
  exact cell_curve ⟨F,H⟩

theorem curvature_square {P : PhysicalSection T} {V : C(TimeInterval T,CellL2)}
    (H : ∀ t : TimeInterval T,(V t : ℝ → ℝ) =ᵐ[cellMeasure] fun y => ∑ i,P.X t.val i*iteratedDeriv 2 (P.b i) y)
    (t : TimeInterval T) :
    ‖V t‖^2=∫ y in (0:ℝ)..1,(∑ i,P.X t.val i*iteratedDeriv 2 (P.b i) y)^2 := by
  rw [← real_inner_self_eq_norm_sq,cell_inner_from_reps (H t).symm (H t).symm]
  simp only [sq]

end KS.Stability