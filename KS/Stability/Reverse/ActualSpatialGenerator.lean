import KS.Stability.Reverse.ActualSpatialSlots
import KS.Stability.Clamped.ReverseRoughAncestorTest
import KS.Stability.Estimates.ChronologicalForces
open Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_actual_spatial_generator
    {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t))) :
    ∀ᵐ r ∂timeMeasure T, ∀ B A : C(ℝ,ℝ),
      ∀ hB : ∀ x,HasDerivAt B (A x) x, ∀ K : ℝ≥0, ∀ hA : LipschitzWith K A,
      ∀ q : ℝ → ℝ,EqOn q (fun y => Real.exp (B y)) (Ioo 0 1) →
      let t := projIcc 0 T.val T.property r
      let E := ancestorExpC B
      let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
      let p := W.agePath t
      let dp := cellVolterra (W.ageCurvature r)
      let Z := cellMulC E (W.ageCurvature r)+(2:ℝ) • cellMulC (E*A) dp+
        weakDerivProduct (E*A) hD p
      let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
        (fun t => hd (timeReverse T t)) b c) W.ageCurvature
      roughCellPair q (F r) (W.ageCurvature r)+2*roughCellPair (deriv q) (F r) dp+
        roughCellPair (deriv (deriv q)) (F r) p =
        (-(d (timeReverse T t))⁻¹^4)*inner ℝ (W.ageCurvature r) Z+
        inner ℝ p ((-(d (timeReverse T t))⁻¹^2) • Z+
          cellMultiplication (b t) (cellMulC E dp+cellMulC (E*A) p)+
          cellMultiplication (c t) (ancestorExp B p)) := by
  let M₀ := explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c
  have H := reverse_actual_rough_ancestor_test φ hφ s l d hd v e M g W b c hc
  filter_upwards [H,W.toCurvaturePath.zero_trace_jet,global_operator_force_ae M₀ W.ageCurvature] with r R J F
  intro B A hB K hA q he t E hD p dp Z F₀
  have row := (reverse_actual_spatial_slots J (F₀ r) B A hB hA q he).2
  change _=inner ℝ (F₀ r) Z at row
  change F₀ r=M₀ t (W.ageCurvature r) at F
  exact row.trans ((congrArg (fun v : CellL2 => inner ℝ v Z) F).trans (R B A hB K hA))

end KS.Stability
