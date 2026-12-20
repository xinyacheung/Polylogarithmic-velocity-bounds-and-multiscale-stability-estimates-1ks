import KS.Stability.Ritz.ProjectorPrimitive
open Set MeasureTheory
namespace KS.Stability
/-- Each cell average gives its true L² orthogonal residual and the
primitive bound on precisely that residual. -/
theorem shock_ritz_cell_complement (f : ℝ→ℝ) {a b : ℝ} (ab : a<b)
    (i1 : IntervalIntegrable f volume a b) (i2 : IntervalIntegrable (fun x=>(f x)^2) volume a b) :
    let m:=(∫ x in a..b,f x)/(b-a)
    let g:=fun x=>f x-m
    let G:=fun x=>∫ s in a..x,g s
    (∫ x in a..b,g x)=0 ∧
    (b-a)*m^2+(∫ x in a..b,(g x)^2)=∫ x in a..b,(f x)^2 ∧
    (∫ x in a..b,(G x)^2)≤((b-a)/2)^2*(∫ x in a..b,(g x)^2) := by
  intro m g G
  have mean : (b-a)*m=∫ x in a..b,f x:=by dsimp only [m];field_simp
  have ig : IntervalIntegrable g volume a b:=i1.sub intervalIntegrable_const
  have zero : (∫ x in a..b,g x)=0:=by
    dsimp only [g];rw [intervalIntegral.integral_sub i1 intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,mean];ring
  have split : (fun x=>(g x)^2)=fun x=>(f x)^2-(2*m)*f x+m^2:=by funext x;dsimp only [g];ring
  have ig2 : IntervalIntegrable (fun x=>(g x)^2) volume a b:=by
    rw [split];exact (i2.sub (i1.const_mul _)).add intervalIntegrable_const
  refine ⟨zero,?_,shock_ritz_projector_primitive g ab.le ig ig2 zero⟩
  rw [split,intervalIntegral.integral_add (i2.sub (i1.const_mul (2*m))) intervalIntegrable_const,
    intervalIntegral.integral_sub i2 (i1.const_mul (2*m)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,←mean]
  ring
end KS.Stability