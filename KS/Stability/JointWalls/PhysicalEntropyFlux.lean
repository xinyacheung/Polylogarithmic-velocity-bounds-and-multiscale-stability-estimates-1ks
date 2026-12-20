import KS.Stability.PhysicalSpace.SlopePDE
import KS.Stability.JointWalls.PhysicalReceiverWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Fixed-time balance of the actual background entropy on a forward
interval moving at the velocity of its left endpoint. Its Burgers defect
has a definite sign whenever the reference lies below both velocities. -/
theorem joint_wall_physical_entropy_flux (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t : ℝ} (ht : 0<t) (x h p : ℝ) :
    let U:=physicalKSHeightSlope φ hφ t
    let V:=fun i=>iteratedDeriv i U
    let Ut:=fun y=>deriv (fun s=>physicalKSHeightSlope φ hφ s y) t
    let f:=fun y=>U y-p
    let J:=fun y=>f y*(V 1 y+V 3 y)-V 1 y*V 2 y
    let a:=f x
    let b:=f (x+h)
    (∫ y in x..x+h,f y*Ut y)+U x*(b^2-a^2)/2=
      -(b-a)^2*(2*b+a)/6-(J (x+h)-J x)+(∫ y in x..x+h,(V 1 y)^2-(V 2 y)^2) := by
  intro U V Ut f J a b
  have sm:=physicalKSHeightSlope_space_contDiff_four φ hφ ht
  have vd (i : ℕ) (hi : i<4) (y : ℝ) : HasDerivAt (V i) (V (i+1) y) y:=by
    simpa only [V,iteratedDeriv_succ] using (sm.differentiable_iteratedDeriv i (by exact_mod_cast hi) y).hasDerivAt
  have vc (i : ℕ) (hi : i≤4) : Continuous (V i):=sm.continuous_iteratedDeriv i (by exact_mod_cast hi)
  have f': ∀ y,HasDerivAt f (V 1 y) y:=fun y=>by simpa only [V,f,U,iteratedDeriv_zero] using (vd 0 (by decide) y).sub_const p
  have fc : Continuous f:=sm.continuous.sub continuous_const
  have time (y : ℝ) : Ut y= -(V 4 y)-V 2 y-U y*V 1 y:=by
    simpa only [Ut,V,U,iteratedDeriv_one] using (hasDerivAt_physicalKSHeightSlope_PDE φ hφ ht y).deriv
  have tc : Continuous Ut:=(((vc 4 (by decide)).neg.sub (vc 2 (by decide))).sub (sm.continuous.mul (vc 1 (by decide)))).congr (fun y=>(time y).symm)
  let F:=fun y=>p*(f y)^2/2+(f y)^3/3+J y
  let E:=fun y=>(V 1 y)^2-(V 2 y)^2
  have ec : Continuous E:=((vc 1 (by decide)).pow 2).sub ((vc 2 (by decide)).pow 2)
  have dF (y : ℝ) : HasDerivAt F (E y-f y*Ut y) y:=by
    have H:=((((f' y).pow 2).const_mul p).div_const 2).add (((f' y).pow 3).div_const 3)
    have Q:=((f' y).mul ((vd 1 (by decide) y).add (vd 3 (by decide) y))).sub ((vd 1 (by decide) y).mul (vd 2 (by decide) y))
    convert H.add Q using 1
    rw [time]
    dsimp only [E,f,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    ring
  have bound:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=x+h)
    (fun y _=>dF y) ((ec.sub (fc.mul tc)).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (f:=E) (g:=fun y=>f y*Ut y) (ec.intervalIntegrable ..) ((fc.mul tc).intervalIntegrable ..)] at bound
  change (∫ y in x..x+h,E y)-(∫ y in x..x+h,f y*Ut y)=
    (p*b^2/2+b^3/3+J (x+h))-(p*a^2/2+a^3/3+J x) at bound
  change (∫ y in x..x+h,f y*Ut y)+U x*(b^2-a^2)/2=
    -(b-a)^2*(2*b+a)/6-(J (x+h)-J x)+(∫ y in x..x+h,E y)
  rw [show U x=a+p by dsimp only [a,f];ring]
  linarith only [bound]
end KS.Stability
