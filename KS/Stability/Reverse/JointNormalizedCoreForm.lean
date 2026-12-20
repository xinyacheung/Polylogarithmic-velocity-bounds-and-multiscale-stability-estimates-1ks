import KS.Stability.Reverse.JointAffineCoreExtension
import Mathlib.Analysis.Calculus.Deriv.Shift
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Exact frequency and Jacobian for the static normalized test, including the
lower-order coefficients and both otherwise free traces. -/
theorem reverse_joint_normalized_core_form (F w B V : ℝ → ℝ) (k ξ H : ℝ) (kp : 0<k) :
    let G := fun y => F (ξ+k⁻¹*y)
    let y := fun x => k*(x-ξ)
    k^3*(∫ z in (-H)..H,w z*(deriv (deriv G) z)^2+B z*(deriv G z)^2+V z*(G z)^2)=
      ∫ x in (ξ-H/k)..(ξ+H/k),w (y x)*(deriv (deriv F) x)^2+k^2*B (y x)*(deriv F x)^2+k^4*V (y x)*(F x)^2 ∧
    k^3*((G 0)^2+(deriv G 0)^2+(∫ x in (-H)..H,(deriv (deriv G) x)^2))=
      k^3*(F ξ)^2+k*(deriv F ξ)^2+(∫ x in (ξ-H/k)..(ξ+H/k),(deriv (deriv F) x)^2) := by
  intro G y
  let loc := fun z : ℝ => ξ+k⁻¹*z
  have inv (z : ℝ) : y (loc z)=z := by dsimp only [y,loc]; field_simp; ring
  have coord (f : ℝ → ℝ) (z : ℝ) : deriv (fun s => f (loc s)) z=k⁻¹*deriv f (loc z) := by
    change deriv (fun s => (fun t => f (ξ+t)) (k⁻¹*s)) z=_
    rw [deriv_comp_mul_left (k⁻¹) (fun t => f (ξ+t)) z,deriv_comp_const_add]; rfl
  have d₁ : deriv G=fun z => k⁻¹*deriv F (loc z) := funext (coord F)
  have d₂ : deriv (deriv G)=fun z => k⁻¹*(k⁻¹*deriv (deriv F) (loc z)) := by
    rw [d₁]; funext z; rw [deriv_const_mul_field,coord]
  have changeVar (f : ℝ → ℝ) : (∫ z in (-H)..H,f (loc z))=k*(∫ x in (ξ-H/k)..(ξ+H/k),f x) := by
    change (∫ z in (-H)..H,(fun x => f (ξ+x)) (k⁻¹*z))=_
    change (∫ z in (-H)..H,f (ξ+k⁻¹*z))=_
    rw [intervalIntegral.integral_comp_add_mul f (inv_ne_zero kp.ne') ξ,inv_inv,smul_eq_mul]
    rw [show ξ+k⁻¹*(-H)=ξ-H/k by ring,show ξ+k⁻¹*H=ξ+H/k by ring]
  let P := fun x => w (y x)*(deriv (deriv F) x)^2+k^2*B (y x)*(deriv F x)^2+k^4*V (y x)*(F x)^2
  have I : (fun z => w z*(deriv (deriv G) z)^2+B z*(deriv G z)^2+V z*(G z)^2)=fun z => (k⁻¹)^4*P (loc z) := by
    funext z; rw [d₂,d₁]; dsimp only [P,G,loc] at *
    rw [inv]; field_simp
  have J : (fun z => (deriv (deriv G) z)^2)=fun z => (k⁻¹)^4*(deriv (deriv F) (loc z))^2 := by
    funext z; rw [d₂]; ring
  constructor
  · rw [I,intervalIntegral.integral_const_mul,changeVar]; change _ = ∫ x in (ξ-H/k)..(ξ+H/k),P x; field_simp
  · rw [J,intervalIntegral.integral_const_mul,changeVar (fun x => (deriv (deriv F) x)^2),d₁]
    dsimp only [G,loc]; rw [mul_zero,add_zero]; field_simp
end KS.Stability


