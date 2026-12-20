import KS.Stability.Estimates.ZeroTracePhysicalBilinear
import KS.Stability.Reverse.ActualSpatialSlots
import KS.Stability.Clamped.ReverseLocalRoughMultiplier
import KS.Stability.Clamped.ReverseWeightForm
import KS.Stability.Estimates.LayeredMaterial

open Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The SAME actual forward path accepts every C1/Lipschitz-slope exponential
on one common full-measure set. The test is not a new solution or column.
The weight can be chosen after r; time differentiability is a separate input. -/
theorem actual_forward_rough_ancestor_test
    {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2) (W : ClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t)) :
    ∀ᵐ r ∂timeMeasure T, ∀ B A : C(ℝ,ℝ),
      ∀ hB : ∀ x,HasDerivAt B (A x) x, ∀ K : ℝ≥0, ∀ hA : LipschitzWith K A,
      let t := projIcc 0 T.val T.property r
      let E := ancestorExpC B
      let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
      let p := W.path t
      let dp := cellVolterra (W.curvature r)
      let Z := cellMulC E (W.curvature r)+(2:ℝ) • cellMulC (E*A) dp+
        weakDerivProduct (E*A) hD p
      inner ℝ (explicitCurvatureTimeGenerator d hd b c t (W.curvature r)) Z =
        (-(d t)⁻¹^4)*inner ℝ (W.curvature r) Z+
        inner ℝ p ((-(d t)⁻¹^2) • Z+
          cellMultiplication (b t) (cellMulC E dp+cellMulC (E*A) p)+
          cellMultiplication (c t) (ancestorExp B p)) := by
  have H := (forward_physical_jet_bilinear_time_law φ hφ s l d hd v e M g W b c hc).2.2
  filter_upwards [H,clamped_curvature_zero_trace_jet W] with r hr hj
  intro B A hB K hA
  exact hr _ _ _ (ancestor_exp_rough_jet hj B A hB hA)

theorem actual_forward_spatial_generator
    {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2) (W : ClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t)) :
    ∀ᵐ r ∂timeMeasure T, ∀ B A : C(ℝ,ℝ),
      ∀ hB : ∀ x,HasDerivAt B (A x) x, ∀ K : ℝ≥0, ∀ hA : LipschitzWith K A,
      ∀ q : ℝ → ℝ,EqOn q (fun y => Real.exp (B y)) (Ioo 0 1) →
      let t := projIcc 0 T.val T.property r
      let E := ancestorExpC B
      let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
      let p := W.path t
      let dp := cellVolterra (W.curvature r)
      let Z := cellMulC E (W.curvature r)+(2:ℝ) • cellMulC (E*A) dp+
        weakDerivProduct (E*A) hD p
      let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
      roughCellPair q (F r) (W.curvature r)+2*roughCellPair (deriv q) (F r) dp+
        roughCellPair (deriv (deriv q)) (F r) p =
        (-(d t)⁻¹^4)*inner ℝ (W.curvature r) Z+
        inner ℝ p ((-(d t)⁻¹^2) • Z+
          cellMultiplication (b t) (cellMulC E dp+cellMulC (E*A) p)+
          cellMultiplication (c t) (ancestorExp B p)) := by
  let M₀ := explicitCurvatureTimeGenerator d hd b c
  have H := actual_forward_rough_ancestor_test φ hφ s l d hd v e M g W b c hc
  filter_upwards [H,clamped_curvature_zero_trace_jet W,global_operator_force_ae M₀ W.curvature] with r R J F
  intro B A hB K hA q he t E hD p dp Z F₀
  have row := (reverse_actual_spatial_slots J (F₀ r) B A hB hA q he).2
  change _=inner ℝ (F₀ r) Z at row
  change F₀ r=M₀ t (W.curvature r) at F
  exact row.trans ((congrArg (fun v : CellL2 => inner ℝ v Z) F).trans (R B A hB K hA))
end KS.Stability
