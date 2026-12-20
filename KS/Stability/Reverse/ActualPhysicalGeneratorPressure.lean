import KS.Stability.Reverse.ActualMaterialFlux
import KS.Stability.Reverse.ActualPhysicalSpatialSquares
import KS.Stability.Reverse.PhysicalSquareScaling
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_actual_physical_generator_pressure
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
      ∀ (n : ℕ) (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (qt : ℝ → ℝ),
      MemLp qt ∞ cellMeasure →
      (∀ᵐ y ∂cellMeasure,qt y/2+β y*deriv q y/2+q y*deriv U (X y)/2=
        q y*physicalFiniteSignedWeakPressure j 0 0 (t,X y)) →
      roughCellPair qt p p/2+(roughCellPair q (F r) z+2*roughCellPair (deriv q) (F r) dp+
        roughCellPair (deriv (deriv q)) (F r) p) =
        -(∫ x,(deriv (deriv Y) x+(S x)^2*Y x)^2-(2*S x*deriv Y x+deriv S x*Y x)^2)+
          (∫ x,(deriv Y x)^2-(S x*Y x)^2)+
          (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2) := by
  filter_upwards [reverse_actual_physical_spatial_squares φ hφ s hs l d hd v e M g W b c hc,
    W.toCurvaturePath.zero_trace_jet] with r gen jet
  intro B A hB K hA B₂ A₂ hB₂ K₂ hA₂ bv av q eq u f t left w X U β p z dp E hD Z F S jets Y n j qt ht mat
  let P := ancestorExp B p
  let D := cellMulC E dp+cellMulC (E*A) p
  have H := zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A hB hA)
  change C1ZeroExtension P D Z at H
  let E₂ := ancestorExpC B₂
  let dq := E₂*A₂
  have exp₂ (y : ℝ) : E₂ y=Real.exp (2*B y) := congrArg Real.exp (bv y)
  have ex : (fun y => Real.exp (2*B y))=(E₂:ℝ → ℝ) := funext (fun y => (exp₂ y).symm)
  have dq' (y : ℝ) : HasDerivAt (fun z => Real.exp (2*B z)) (dq y) y := by
    rw [ex]
    simpa only [E₂,dq,ancestorExpC,ContinuousMap.coe_mk,ContinuousMap.mul_apply,mul_comm] using (hB₂ y).exp
  have pair := reverse_actual_material_flux j B H t left w v e
    (add_pos_of_pos_of_nonneg hs f.property.1) (hd f) q qt dq ht
    (fun y h => (eq h).trans (exp₂ y)) dq' mat
  change roughCellPair qt p p/2+roughCellPair (fun y => β y*dq y/2+deriv U (X y)/2*Real.exp (2*B y)) p p=
    (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2) at pair
  simp_rw [←exp₂] at pair
  have sp := gen B A hB K hA B₂ A₂ hB₂ K₂ hA₂ bv av q eq S jets
  rw [sp]
  linarith only [pair]
end KS.Stability
