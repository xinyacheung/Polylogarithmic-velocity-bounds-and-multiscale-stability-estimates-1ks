import KS.Stability.Reverse.ActualSpatialSquares
import KS.Stability.Reverse.PhysicalSquareScaling
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_actual_physical_spatial_squares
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
      let _P := ancestorExp B p
      let _D := cellMulC E dp+cellMulC (E*A) p
      let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
      let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
        (fun t => hd (timeReverse T t)) b c) W.ageCurvature
      ∀ S : ℝ → ℝ,(∀ᵐ y ∂cellMeasure,A y=w*S (X y) ∧ deriv (A:ℝ → ℝ) y=w^2*deriv S (X y)) →
      let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-left)/w)
      roughCellPair q (F r) z+2*roughCellPair (deriv q) (F r) dp+
        roughCellPair (deriv (deriv q)) (F r) p =
        -(∫ x,(deriv (deriv Y) x+(S x)^2*Y x)^2-(2*S x*deriv Y x+deriv S x*Y x)^2)+
          (∫ x,(deriv Y x)^2-(S x*Y x)^2)+
          roughCellPair (fun y => β y*(ancestorExpC B₂*A₂) y/2+deriv U (X y)/2*ancestorExpC B₂ y) p p := by
  filter_upwards [reverse_actual_spatial_squares φ hφ s hs l d hd v e M g W b c hc,
    W.toCurvaturePath.zero_trace_jet] with r gen jet
  intro B A hB K hA B₂ A₂ hB₂ K₂ hA₂ bv av q eq u f t left w X U β p z dp E hD Z F S jets Y
  let P := ancestorExp B p
  let D := cellMulC E dp+cellMulC (E*A) p
  have H := zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A hB hA)
  change C1ZeroExtension P D Z at H
  obtain ⟨i₄,i₂⟩ := reverse_physical_square_scaling H left w (hd f) S (deriv S) A (deriv (A:ℝ → ℝ)) jets
  rw [i₄,i₂]
  simpa only [neg_mul] using gen B A hB K hA B₂ A₂ hB₂ K₂ hA₂ bv av q eq
end KS.Stability
