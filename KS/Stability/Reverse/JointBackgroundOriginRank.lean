import KS.Stability.Reverse.JointBackgroundPhysicalRank
open Set MeasureTheory
namespace KS.Stability

/-- S2 converts the zero-origin half-line bounds to the free test. The
coefficient 1/4 results from the actual total mass ∫Φ'=-2. -/
theorem reverse_joint_background_origin_rank (D f : ℝ→ℝ) (iD : Integrable D)
    (iF : Integrable (fun x => D x*f x)) (iQ : Integrable (fun x => D x*(f x)^2))
    (mass : (∫ x,D x)= -2) :
    let V := fun x => f x-f 0
    (∫ x,D x*(f x)^2)/2+(∫ x,D x*f x)^2/4 =
      (∫ x,D x*(V x)^2)/2+(f 0+(∫ x,D x*f x)/2)^2 := by
  intro V
  have E (x : ℝ) : D x*(V x)^2=D x*(f x)^2-(2*f 0)*(D x*f x)+(f 0)^2*D x := by dsimp [V]; ring
  simp_rw [E]
  rw [integral_add (f:=fun x => D x*(f x)^2-(2*f 0)*(D x*f x)) (g:=fun x => (f 0)^2*D x) (iQ.sub (iF.const_mul _)) (iD.const_mul _),integral_sub (f:=fun x => D x*(f x)^2) (g:=fun x => (2*f 0)*(D x*f x)) iQ (iF.const_mul _),
    integral_const_mul,integral_const_mul,mass]
  ring

/-- The nonzero slope at the splitting point remains free. The curvature
gap on the subspace f(0)=0 supplies the rank-one bound for any test. -/
theorem reverse_joint_background_free_rank (D f : ℝ→ℝ) {γ : ℝ} (iD : Integrable D)
    (iF : Integrable (fun x => D x*f x)) (iQ : Integrable (fun x => D x*(f x)^2))
    (mass : (∫ x,D x)= -2) :
    let V := fun x => f x-f 0
    γ*(∫ x,(deriv (deriv V) x)^2)≤(∫ x,(deriv (deriv V) x)^2)+(∫ x,D x*(V x)^2)/2 →
    γ*(∫ x,(deriv (deriv f) x)^2)≤(∫ x,(deriv (deriv f) x)^2)+
      (∫ x,D x*(f x)^2)/2+(∫ x,D x*f x)^2/4 := by
  intro V low
  have E := reverse_joint_background_origin_rank D f iD iF iQ mass
  have dv : deriv V=deriv f := by funext x; exact deriv_sub_const (f 0)
  rw [dv] at low
  change _=(∫ x,D x*(V x)^2)/2+_ at E
  nlinarith only [E,low,sq_nonneg (f 0+(∫ x,D x*f x)/2)]
end KS.Stability
