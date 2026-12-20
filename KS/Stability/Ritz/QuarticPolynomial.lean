import KS.Stability.Ritz.QuarticSlots
open Set MeasureTheory
namespace KS.Stability
/-- The two lower quartic coefficients written in terms of actual jet
values. Every monomial contains a positive-order wave derivative. -/
theorem shock_ritz_quartic_polynomial (P A B C D : ℝ→ℝ)
    (pa : ∀ x,HasDerivAt P (A x) x) (ab : ∀ x,HasDerivAt A (B x) x)
    (bc : ∀ x,HasDerivAt B (C x) x) (cd : ∀ x,HasDerivAt C (D x) x) (x : ℝ) :
    let F:=fun z=>(P z)^4
    let G:=fun z=>(P z)^5
    let p:=P x;let a:=A x;let b:=B x;let c:=C x;let d:=D x
    iteratedDeriv 2 F x=12*p^2*a^2+4*p^3*b ∧
    iteratedDeriv 4 F x=24*a^4+144*p*a^2*b+36*p^2*b^2+48*p^2*a*c+4*p^3*d ∧
    deriv G x=5*p^4*a := by
  intro F G p a b c d
  let R:=fun y=>4*(P y)^3*A y
  let S:=fun y=>12*(P y)^2*(A y)^2+4*(P y)^3*B y
  let T:=fun y=>24*P y*(A y)^3+36*(P y)^2*A y*B y+4*(P y)^3*C y
  have P1 : deriv F=R:=by
    funext y;convert ((pa y).pow 4).deriv using 1
  have P2 : deriv R=S:=by
    funext y
    have H:=((((pa y).pow 3).const_mul 4).mul (ab y)).deriv
    convert H using 1; dsimp only [R,S,Pi.pow_apply,Pi.mul_apply]; norm_num; ring
  have P3 : deriv S=T:=by
    funext y
    have H:=(((((pa y).pow 2).const_mul 12).mul ((ab y).pow 2)).add ((((pa y).pow 3).const_mul 4).mul (bc y))).deriv
    convert H using 1; dsimp only [S,T,Pi.pow_apply,Pi.mul_apply,Pi.add_apply]; norm_num; ring
  have H:=((((((pa x).const_mul 24).mul ((ab x).pow 3)).add (((((pa x).pow 2).const_mul 36).mul (ab x)).mul (bc x))).add ((((pa x).pow 3).const_mul 4).mul (cd x)))).deriv
  have D4 : deriv T x=24*a^4+144*p*a^2*b+36*p^2*b^2+48*p^2*a*c+4*p^3*d:=by
    convert H using 1; dsimp only [T,p,a,b,c,d,Pi.pow_apply,Pi.mul_apply,Pi.add_apply]; norm_num; ring
  have five:=((pa x).pow 5).deriv
  refine ⟨?_,?_,?_⟩
  · simp only [iteratedDeriv_succ,iteratedDeriv_zero,P1,P2];rfl
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero,P1,P2,P3] using D4
  · convert five using 1
end KS.Stability
