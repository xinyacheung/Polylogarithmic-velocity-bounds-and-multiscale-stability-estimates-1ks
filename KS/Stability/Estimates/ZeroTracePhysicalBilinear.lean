import KS.Stability.Estimates.ZeroTraceCurvatureMembership
import KS.Stability.Clamped.ReverseBilinearTimeLaw

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

/-- A zero-trace weak derivative is its genuine left Volterra primitive. -/
theorem zero_trace_derivative_volterra {p dp : CellL2}
    (H : CellZeroTraceDerivative p dp) : cellVolterra dp=p := by
  apply ext_inner_right ℝ
  intro z
  apply cell_restrict_dense.induction_on
    (p := fun z => inner ℝ (cellVolterra dp) z=inner ℝ p z) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro q
  rw [volterra_duality]
  have ht := H (cellRightPrimitiveC q) (-q) (fun x => right_primitive_deriv q x)
  rw [map_neg,inner_neg_right] at ht
  linarith

theorem zero_jet_volterra {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) : cellVolterra h=dp :=
  zero_trace_derivative_volterra H.2

theorem zero_jet_double_volterra {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) : cellVolterra (cellVolterra h)=p := by
  rw [zero_jet_volterra H,zero_trace_derivative_volterra H.1]

theorem zero_jet_reconstruction {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) : curvatureReconstruct h=p := by
  apply ext_inner_right ℝ
  intro q
  exact (ContinuousLinearMap.adjoint_inner_left cellResolventD2 q h).trans
    (zero_jet_green_pair H q).symm

/-- Exact original lower-order operator on a genuine test jet. -/
theorem zero_jet_lower_action
    (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (t : TimeInterval T)
    {p dp h : CellL2} (H : CellZeroTraceJet p dp h) :
    curvatureLower d hd b c t h =
      (-(d t)⁻¹^2) • h + cellMultiplication (b t) dp + cellMultiplication (c t) p := by
  change (-(d t)⁻¹^2) • h + cellMultiplication (b t) (cellVolterra h) +
    cellMultiplication (c t) (cellVolterra (cellVolterra h)) = _
  rw [zero_jet_double_volterra H,zero_jet_volterra H]

theorem explicit_generator_physical_jet_pair
    (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (t : TimeInterval T)
    (z : CellL2) {p dp h : CellL2} (H : CellZeroTraceJet p dp h) :
    inner ℝ (explicitCurvatureTimeGenerator d hd b c t z) h =
      (-(d t)⁻¹^4)*inner ℝ z h + inner ℝ (curvatureReconstruct z)
        ((-(d t)⁻¹^2) • h + cellMultiplication (b t) dp + cellMultiplication (c t) p) := by
  rw [explicit_curvature_generator_pair d hd b c t z h (zero_jet_curvature_mem H),
    zero_jet_lower_action d hd b c t H]

/-- One null set is chosen BEFORE all jet tests, so the test jet may depend
on time (e.g. actual forward/reverse wall transfer) without a new null set. -/
theorem green_physical_jet_energy_pair
    (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (w : TimeInterval T → CellL2)
    (Z : TimeL2 T)
    (hz : ∀ᵐ r ∂timeMeasure T,
      w (projIcc 0 T.val T.property r)=curvatureReconstruct (Z r)) :
    ∀ᵐ r ∂timeMeasure T, ∀ p dp h : CellL2, CellZeroTraceJet p dp h →
      let t := projIcc 0 T.val T.property r
      inner ℝ (explicitCurvatureTimeGenerator d hd b c t (Z r)) h =
        (-(d t)⁻¹^4)*inner ℝ (Z r) h + inner ℝ (w t)
          ((-(d t)⁻¹^2) • h + cellMultiplication (b t) dp + cellMultiplication (c t) p) := by
  filter_upwards [hz] with r hr
  intro p dp h H
  have ht := explicit_generator_physical_jet_pair d hd b c
    (projIcc 0 T.val T.property r) (Z r) H
  rw [← hr] at ht
  exact ht

/-- The original forward integrand and integral law, now on every genuine
test jet without a curvature-space premise or an unresolved lower operator. -/
theorem forward_physical_jet_bilinear_time_law
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (f : CellL2) (W : ClampedEvolution φ hφ s l d v e M f)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y = deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t)) :
    let θ := projIcc 0 T.val T.property
    let F := fun r => explicitCurvatureTimeGenerator d hd b c (θ r) (W.curvature r)
    MemLp F 2 (timeMeasure T) ∧
      (∀ t : TimeInterval T, cellResolventD2 (W.path t-f) = ∫ r in (0:ℝ)..t.val,F r) ∧
      ∀ᵐ r ∂timeMeasure T, ∀ p dp h : CellL2, CellZeroTraceJet p dp h →
        inner ℝ (F r) h = (-(d (θ r))⁻¹^4)*inner ℝ (W.curvature r) h +
          inner ℝ (W.path (θ r)) ((-(d (θ r))⁻¹^2) • h +
            cellMultiplication (b (θ r)) dp + cellMultiplication (c (θ r)) p) := by
  have H := forward_explicit_bilinear_time_law φ hφ s l d hd v e M f W b c hc
  refine ⟨H.1,H.2.1,?_⟩
  filter_upwards [H.2.2] with r hr
  intro p dp h Hj
  have ht := hr h (zero_jet_curvature_mem Hj)
  rw [zero_jet_lower_action d hd b c (projIcc 0 T.val T.property r) Hj] at ht
  exact ht

/-- The same original reverse integrand in terminal age, with the true
reflected width and the original (not adjoint) test coefficients. -/
theorem reverse_physical_jet_bilinear_time_law
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y = e/(2*d (timeReverse T t))) :
    let dr := d.comp (timeReverse T)
    let hdr := fun t => hd (timeReverse T t)
    let θ := projIcc 0 T.val T.property
    let F := fun r => explicitCurvatureTimeGenerator dr hdr b c (θ r) (W.ageCurvature r)
    MemLp F 2 (timeMeasure T) ∧
      (∀ t : TimeInterval T, cellResolventD2 (W.agePath t-g) = ∫ r in (0:ℝ)..t.val,F r) ∧
      ∀ᵐ r ∂timeMeasure T, ∀ p dp h : CellL2, CellZeroTraceJet p dp h →
        inner ℝ (F r) h = (-(dr (θ r))⁻¹^4)*inner ℝ (W.ageCurvature r) h +
          inner ℝ (W.agePath (θ r)) ((-(dr (θ r))⁻¹^2) • h +
            cellMultiplication (b (θ r)) dp + cellMultiplication (c (θ r)) p) := by
  have H := reverse_explicit_bilinear_time_law φ hφ s l d hd v e M g W b c hc
  refine ⟨H.1,H.2.1,?_⟩
  filter_upwards [H.2.2] with r hr
  intro p dp h Hj
  have ht := hr h (zero_jet_curvature_mem Hj)
  rw [zero_jet_lower_action (d.comp (timeReverse T))
    (fun t => hd (timeReverse T t)) b c (projIcc 0 T.val T.property r) Hj] at ht
  exact ht

end KS.Stability
