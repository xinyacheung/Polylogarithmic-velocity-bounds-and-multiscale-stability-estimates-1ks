import KS.Stability.Clamped.ReverseLocalRoughMultiplier
import KS.Stability.Clamped.ReverseWeightForm
import KS.Stability.Estimates.LayeredMaterial

open Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The SAME actual reverse path accepts every C1/Lipschitz-slope exponential
on one common full-measure set. The test is not a new solution or column.
The weight can be chosen after r; time differentiability is a separate input. -/
theorem reverse_actual_rough_ancestor_test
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
      let t := projIcc 0 T.val T.property r
      let E := ancestorExpC B
      let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
      let p := W.agePath t
      let dp := cellVolterra (W.ageCurvature r)
      let Z := cellMulC E (W.ageCurvature r)+(2:ℝ) • cellMulC (E*A) dp+
        weakDerivProduct (E*A) hD p
      inner ℝ (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
        (fun t => hd (timeReverse T t)) b c t (W.ageCurvature r)) Z =
        (-(d (timeReverse T t))⁻¹^4)*inner ℝ (W.ageCurvature r) Z+
        inner ℝ p ((-(d (timeReverse T t))⁻¹^2) • Z+
          cellMultiplication (b t) (cellMulC E dp+cellMulC (E*A) p)+
          cellMultiplication (c t) (ancestorExp B p)) := by
  have H := (reverse_physical_jet_bilinear_time_law φ hφ s l d hd v e M g W b c hc).2.2
  filter_upwards [H,W.toCurvaturePath.zero_trace_jet] with r hr hj
  intro B A hB K hA
  exact hr _ _ _ (ancestor_exp_rough_jet hj B A hB hA)

/-- Reference-to-physical material sign in terminal age. `Bt` denotes the
physical time derivative at fixed x; the age derivative is minus Bt minus
the wall velocity times Bx. No material term changes to +D_U B. -/
theorem reverse_ancestor_material_sign
    (d v e y U q Bt Bx : ℝ) (hd : d≠0) :
    -(e/d-q)/2+((v+e*y-U)/d)*(d*Bx)+e/(2*d)-
      (Bt+(v+e*y)*Bx)=q/2-(Bt+U*Bx) := by
  field_simp
  ring

/-- Actual finite-layer material identities leave an UPPER open-foot cost.
The geometric and slope squares retain their full negative signs. -/
theorem reverse_layer_material_decomposition {ι : Type*}
    (S : Finset ι) (θ dt dx ec G : ι → ℝ) (U e : ℝ)
    (hmat : ∀ j ∈ S,dt j+U*dx j=e-ec j+G j+(dx j)^2/2) :
    -(∑ j ∈ S,θ j*dt j)/2-U*((∑ j ∈ S,θ j*dx j)/2)=
      -(∑ j ∈ S,θ j)*e/2+(∑ j ∈ S,θ j*ec j)/2-
        (∑ j ∈ S,θ j*G j)/2-(∑ j ∈ S,θ j*(dx j)^2)/4 := by
  have hsum : (∑ j ∈ S,θ j*dt j)+U*(∑ j ∈ S,θ j*dx j)=
      (∑ j ∈ S,θ j)*e-(∑ j ∈ S,θ j*ec j)+
        (∑ j ∈ S,θ j*G j)+(∑ j ∈ S,θ j*(dx j)^2)/2 := by
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    rw [div_eq_mul_inv,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    nlinarith only [congrArg (fun z : ℝ => θ j*z) (hmat j hj)]
  linarith

end KS.Stability
