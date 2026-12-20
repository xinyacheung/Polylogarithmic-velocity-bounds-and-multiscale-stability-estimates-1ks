import KS.Stability.Estimates.SameWindowPhysicalCancellation
import KS.Stability.Estimates.ChronologicalPhysicalLaws

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

/-- Actual forward and reflected reverse forces, tested against the actual
opposite curvatures on one common physical-time conull set. -/
theorem actual_chronological_force_pair_eq
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f)
    (V : ReverseClampedEvolution φ hφ s l d v e M g)
    (bf cf br cr : C(TimeInterval T,CellCoeffs))
    (hcf : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      bf t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      cf t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (hcr : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      br t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      cr t y=e/(2*d (timeReverse T t))) :
    let Bf := explicitCurvatureTimeGenerator d hd bf cf
    let Br := explicitCurvatureTimeGenerator (d.comp (timeReverse T))
      (fun t => hd (timeReverse T t)) br cr
    let F := globalOperatorForce Bf W.curvature
    let G := timeReflection T.val (globalOperatorForce Br V.ageCurvature)
    let Z := timeExtend W.curvature
    let H := timeReflection T.val (timeExtend V.ageCurvature)
    ∀ᵐ r ∂timeMeasure T,inner ℝ (F r) (H r)=inner ℝ (G r) (Z r) := by
  intro Bf Br F G Z H
  let θ := projIcc 0 T.val T.property
  have HF := (forward_chronological_form φ hφ s l d hd v e M f W bf cf hcf).2
  have HG := (reverse_chronological_form φ hφ s l d hd v e M g V br cr hcr).2
  filter_upwards [HF,HG,clamped_curvature_zero_trace_jet W,
    chronological_reverse_jet V,time_extend_restrict W.curvature]
    with r hF hG hP hQ hZ
  have HP : CellZeroTraceJet (W.path (θ r)) (cellVolterra (Z r)) (Z r) := by
    change Z r=W.curvature r at hZ
    rw [hZ]
    exact hP
  have HQ : CellZeroTraceJet (V.physicalPath (θ r)) (cellVolterra (H r)) (H r) := hQ
  have hf := hF _ _ _ HQ
  have hg := hG _ _ _ HP
  rw [hf,hg]
  apply same_window_physical_integrands_eq φ hφ (s+(θ r).val)
    (add_pos_of_pos_of_nonneg hs (θ r).property.1) (l (θ r)) (d (θ r)) v e (hd (θ r))
    HP HQ (bf (θ r)) (cf (θ r)) (br (timeReverse T (θ r))) (cr (timeReverse T (θ r)))
  intro y
  have HR := hcr (timeReverse T (θ r)) y
  rw [reverse_time_twice (θ r)] at HR
  exact ⟨(hcf (θ r) y).1,(hcf (θ r) y).2,HR.1,HR.2⟩

end KS.Stability
