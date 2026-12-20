import KS.Stability.Reverse.PhysicalJetPullback
import KS.Stability.Reverse.WeightedJetReps
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem normalized_sq (p : CellL2) : (∫ y,(p y)^2 ∂cellMeasure)=‖p‖^2 := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply,sq]
/-- Exact conversion of the two raw weighted clamped jets entering the
shell commutator. Both inverse width factors and the physical Jacobian
use the same affine chart as the generator. -/
theorem joint_wall_returned_physical_jets {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (B A : C(ℝ,ℝ)) (hB : ∀ y,HasDerivAt B (A y) y) {K : ℝ≥0} (hA : LipschitzWith K A)
    (l w : ℝ) (hw : 0<w) (S : ℝ → ℝ)
    (slot : ∀ᵐ y ∂cellMeasure,A y=w*S (l+w*y) ∧ deriv (A:ℝ → ℝ) y=w^2*deriv S (l+w*y)) :
    let E := ancestorExpC B
    let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
    let _P := ancestorExp B p
    let _D := cellMulC E dp+cellMulC (E*A) p
    let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
    let b := (Real.sqrt w)⁻¹
    let Y := fun x : ℝ => b*jetRep Z ((x-l)/w)
    (∫ x,(deriv Y x-S x*Y x)^2)=w⁻¹^2*‖ancestorExp B dp‖^2 ∧
    (∫ x,(deriv (deriv Y) x-2*(S x*deriv Y x)+S x^2*Y x-deriv S x*Y x)^2)=
      w⁻¹^4*‖ancestorExp B z‖^2 := by
  intro E hD P D Z b Y
  have H := zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A hB hA)
  change C1ZeroExtension P D Z at H
  obtain ⟨ip,op⟩ := reverse_physical_zerojet_pullback H l w hw
  change ∀ᵐ y ∂cellMeasure,Y (l+w*y)=b*P y ∧ deriv Y (l+w*y)=(b/w)*D y ∧
    deriv (deriv Y) (l+w*y)=((b/w)/w)*Z y at ip
  change ∀ᵐ x ∂volume,x∉Ioc l (l+w) → Y x=0 ∧ deriv Y x=0 ∧ deriv (deriv Y) x=0 at op
  have R := reverse_weighted_jet_reps p dp z B A hB hA
  change ∀ᵐ y ∂cellMeasure,P y=E y*p y ∧ D y=E y*(dp y+A y*p y) ∧
    Z y=E y*(z y+2*A y*dp y+((A y)^2+deriv (A:ℝ → ℝ) y)*p y) at R
  have bs : b^2=w⁻¹ := by dsimp only [b]; rw [inv_pow,Real.sq_sqrt hw.le]
  constructor
  · have H := reverse_physical_integral_from_cell l w (b^2/w^2) hw
      (fun x => (deriv Y x-S x*Y x)^2) (fun y => ((ancestorExp B dp) y)^2)
      (op.mono (fun x hh hx => by obtain ⟨v,d,_⟩ := hh hx; simp [v,d]))
      (by filter_upwards [ip,slot,R,cell_mulC_ae E dp] with y H hy r m
          change (ancestorExp B dp) y=E y*dp y at m
          rw [H.1,H.2.1,r.1,r.2.1,m,hy.1]
          field_simp;ring)
    rw [H,bs,normalized_sq]
    field_simp
  · have H := reverse_physical_integral_from_cell l w (b^2/w^4) hw
      (fun x => (deriv (deriv Y) x-2*(S x*deriv Y x)+S x^2*Y x-deriv S x*Y x)^2)
      (fun y => ((ancestorExp B z) y)^2)
      (op.mono (fun x hh hx => by obtain ⟨v,d,z⟩ := hh hx; simp [v,d,z]))
      (by filter_upwards [ip,slot,R,cell_mulC_ae E z] with y H hy r m
          change (ancestorExp B z) y=E y*z y at m
          rw [H.1,H.2.1,H.2.2,r.1,r.2.1,r.2.2,m,hy.1,hy.2]
          field_simp;ring)
    rw [H,bs,normalized_sq]
    field_simp
end KS.Stability
