import KS.Stability.Reverse.PhysicalJetPullback
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Both genuine conjugated squares retain the same physical wall,
with fourth- and second-order reference forms scaled separately. -/
theorem reverse_physical_square_scaling {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (l w : ℝ) (hw : 0<w)
    (A H₀ a h : ℝ → ℝ)
    (slot : ∀ᵐ y ∂cellMeasure,a y=w*A (l+w*y) ∧ h y=w^2*H₀ (l+w*y)) :
    let b := (Real.sqrt w)⁻¹
    let Y := fun x : ℝ => b*jetRep z ((x-l)/w)
    let L₄ := fun x => (deriv (deriv Y) x+(A x)^2*Y x)^2-
      (2*A x*deriv Y x+H₀ x*Y x)^2
    let L₂ := fun x => (deriv Y x)^2-(A x*Y x)^2
    (∫ x,L₄ x)=w⁻¹^4*(∫ y,(z y+(a y)^2*p y)^2-(2*a y*dp y+h y*p y)^2 ∂cellMeasure) ∧
    (∫ x,L₂ x)=w⁻¹^2*(∫ y,(dp y)^2-(a y*p y)^2 ∂cellMeasure) := by
  intro b Y L₄ L₂
  obtain ⟨ip,op⟩ := reverse_physical_zerojet_pullback H l w hw
  change ∀ᵐ y ∂cellMeasure,Y (l+w*y)=b*p y ∧ deriv Y (l+w*y)=(b/w)*dp y ∧
    deriv (deriv Y) (l+w*y)=((b/w)/w)*z y at ip
  change ∀ᵐ x ∂volume,x∉Ioc l (l+w) → Y x=0 ∧ deriv Y x=0 ∧ deriv (deriv Y) x=0 at op
  have bs : b^2=w⁻¹ := by dsimp only [b]; rw [inv_pow,Real.sq_sqrt hw.le]
  constructor
  · have T := reverse_physical_integral_from_cell l w (b^2/w^4) hw L₄
      (fun y => (z y+(a y)^2*p y)^2-(2*a y*dp y+h y*p y)^2)
    have ht := T (op.mono (fun x hh hx => by obtain ⟨p,d,z⟩ := hh hx; simp [L₄,p,d,z]))
      (by filter_upwards [ip,slot] with y H hy
          obtain ⟨p0,p1,p2⟩ := H
          obtain ⟨a0,h0⟩ := hy
          dsimp only [L₄]
          rw [p0,p1,p2,a0,h0]
          field_simp)
    rw [ht,bs,show w*(w⁻¹/w^4)=w⁻¹^4 by field_simp]
  · have T := reverse_physical_integral_from_cell l w (b^2/w^2) hw L₂
      (fun y => (dp y)^2-(a y*p y)^2)
    have ht := T (op.mono (fun x hh hx => by obtain ⟨p,d,_⟩ := hh hx; simp [L₂,p,d]))
      (by filter_upwards [ip,slot] with y H hy
          obtain ⟨p0,p1,_⟩ := H
          dsimp only [L₂]
          rw [p0,p1,hy.1]
          field_simp)
    rw [ht,bs,show w*(w⁻¹/w^2)=w⁻¹^2 by field_simp]

end KS.Stability
