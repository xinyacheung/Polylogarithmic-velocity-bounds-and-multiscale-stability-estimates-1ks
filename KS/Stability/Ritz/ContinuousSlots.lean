import KS.Stability.Ritz.QuarticPolynomial
open Set MeasureTheory
namespace KS.Stability
/-- The measured ODE reconstructs the continuous fourth derivative.
This supplies continuity of both true lower coefficients including at the
origin where the half-line shooting series was reflected. -/
theorem shock_ritz_continuous_slots (P A B C W : ℝ→ℝ) (ε:ℝ)
    (pa : ∀ x,HasDerivAt P (A x) x) (ab : ∀ x,HasDerivAt A (B x) x)
    (bc : ∀ x,HasDerivAt B (C x) x) (cw : ∀ x,HasDerivAt C (W x) x)
    (ode:∀ x,W x+ε*B x+P x*A x=0) :
    let F:=fun x=>(P x)^4
    Continuous (fun x=> -(3/40:ℝ)*iteratedDeriv 4 F x-(1/2:ℝ)*deriv P x+(3/40:ℝ)*deriv (fun z=>(P z)^5) x) ∧
    Continuous (fun x=>(3/10:ℝ)*iteratedDeriv 2 F x):=by
  intro F
  have p : Continuous P:=continuous_iff_continuousAt.mpr (fun x=>(pa x).continuousAt)
  have a : Continuous A:=continuous_iff_continuousAt.mpr (fun x=>(ab x).continuousAt)
  have b : Continuous B:=continuous_iff_continuousAt.mpr (fun x=>(bc x).continuousAt)
  have c : Continuous C:=continuous_iff_continuousAt.mpr (fun x=>(cw x).continuousAt)
  have we : W=fun x=> -(ε*B x+P x*A x):=by funext x;linarith only [ode x]
  have w : Continuous W:=by rw [we];fun_prop
  have H (x:ℝ):=shock_ritz_quartic_polynomial P A B C W pa ab bc cw x
  have V (x:ℝ) :=(H x).2.1
  have D (x:ℝ) :=(H x).1
  have T (x:ℝ) :=(H x).2.2
  have dP (x:ℝ):deriv P x=A x:=(pa x).deriv
  dsimp only [F];simp_rw [V,D,T,dP]
  constructor <;> fun_prop
end KS.Stability