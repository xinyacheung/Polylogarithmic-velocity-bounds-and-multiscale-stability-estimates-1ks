import KS.Stability.Reverse.ActualSpatialGenerator
import KS.Stability.Reverse.SecondConjugation
import KS.Stability.Reverse.ActualDriftPair
open Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_actual_spatial_squares
    {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t))) :
    ∀ᵐ r ∂timeMeasure T, ∀ B A : C(ℝ,ℝ), ∀ hB : ∀ x,HasDerivAt B (A x) x,
      ∀ K : ℝ≥0, ∀ hA : LipschitzWith K A, ∀ B₂ A₂ : C(ℝ,ℝ),
      ∀ _hB₂ : ∀ x,HasDerivAt B₂ (A₂ x) x, ∀ K₂ : ℝ≥0, ∀ _hA₂ : LipschitzWith K₂ A₂,
      (∀ x,B₂ x=2*B x) → (∀ x,A₂ x=2*A x) →
      ∀ q : ℝ → ℝ,EqOn q (fun y => Real.exp (B₂ y)) (Ioo 0 1) →
      let u := projIcc 0 T.val T.property r
      let f := timeReverse T u
      let t := s+f.val
      let left := l f
      let w := d f
      let X := fun y : ℝ => left+w*y
      let U := physicalKSHeightSlope φ hφ t
      let β := fun y : ℝ => (v+e*y-U (X y))/w
      let p := W.agePath u
      let z := W.ageCurvature r
      let dp := cellVolterra z
      let E := ancestorExpC B
      let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
      let P := ancestorExp B p
      let D := cellMulC E dp+cellMulC (E*A) p
      let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
      let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
        (fun t => hd (timeReverse T t)) b c) W.ageCurvature
      roughCellPair q (F r) z+2*roughCellPair (deriv q) (F r) dp+
        roughCellPair (deriv (deriv q)) (F r) p =
        -w⁻¹^4*(∫ x, ((Z x+(A x)^2*P x)^2-(2*A x*D x+deriv (A:ℝ → ℝ) x*P x)^2) ∂cellMeasure)+
          w⁻¹^2*(∫ x,(D x)^2-(A x*P x)^2 ∂cellMeasure)+
          roughCellPair (fun y => β y*(ancestorExpC B₂*A₂) y/2+deriv U (X y)/2*ancestorExpC B₂ y) p p := by
  have G := reverse_actual_spatial_generator φ hφ s l d hd v e M g W b c hc
  filter_upwards [G,W.toCurvaturePath.zero_trace_jet] with r gen jet
  intro B A hB K hA B₂ A₂ hB₂ K₂ hA₂ bv av q eq u f t left w X U β p z dp E hD P D Z F
  have J : CellZeroTraceJet p dp z := jet
  let E₂ := ancestorExpC B₂
  let h₂ := (ancestor_exp_rough_qualification B₂ A₂ hB₂ hA₂).2.2
  let Z₂ := cellMulC E₂ z+(2:ℝ) • cellMulC (E₂*A₂) dp+weakDerivProduct (E₂*A₂) h₂ p
  let D₂ := cellMulC E₂ dp+cellMulC (E₂*A₂) p
  let P₂ := ancestorExp B₂ p
  have I4 := reverse_principal_conjugation p dp z B A hB hA B₂ A₂ hB₂ hA₂ bv av
  have I2 := reverse_second_conjugation J B A hB hA B₂ A₂ hB₂ hA₂ bv av
  have dE (x : ℝ) : HasDerivAt E₂ ((E₂*A₂) x) x := by
    simpa only [E₂,ancestorExpC,ContinuousMap.coe_mk,ContinuousMap.mul_apply,mul_comm] using (hB₂ x).exp
  have drift := reverse_actual_drift_pair φ hφ (zero_trace_jet_C1 J) t left w v e
    (add_pos_of_pos_of_nonneg hs f.property.1) (hd f) E₂ (E₂*A₂) dE (b u) (c u) (hc u)
  have bin := gen B₂ A₂ hB₂ K₂ hA₂ q eq
  change _= -(w⁻¹^4)*inner ℝ z Z₂+inner ℝ p ((-(w⁻¹^2)) • Z₂+cellMultiplication (b u) D₂+
    cellMultiplication (c u) P₂) at bin
  apply bin.trans
  have split : inner ℝ p ((-(w⁻¹^2)) • Z₂+cellMultiplication (b u) D₂+cellMultiplication (c u) P₂)=
      -(w⁻¹^2)*inner ℝ p Z₂+inner ℝ p (cellMultiplication (b u) D₂+cellMultiplication (c u) P₂) := by
    rw [add_assoc,inner_add_right,real_inner_smul_right]
  rw [split]
  change inner ℝ p (cellMultiplication (b u) D₂+cellMultiplication (c u) P₂)=_ at drift
  rw [drift]
  change inner ℝ z Z₂=_ at I4
  change -(inner ℝ p Z₂)=_ at I2
  rw [I4,←I2]
  ring

end KS.Stability
