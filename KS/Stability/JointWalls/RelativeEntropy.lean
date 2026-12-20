import KS.Stability.JointWalls.PhysicalEntropyFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The actual KS equation at both samples gives dissipation of the
difference of their curvatures. The advective defect is an exact
derivative in the offset whose primitive is the signed cubic increment. -/
theorem joint_wall_relative_entropy (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t : ℝ} (ht : 0<t) (x s : ℝ) :
    let U:=physicalKSHeightSlope φ hφ t
    let V:=fun i=>iteratedDeriv i U
    let v:=fun i z=>V i (z+s)-V i z
    let dv:=deriv (fun τ=>physicalKSHeightSlope φ hφ τ (x+s)-physicalKSHeightSlope φ hφ τ x) t
    let F:=fun z=>v 0 z*(v 1 z+v 3 z)-v 1 z*v 2 z
    let Q:=fun r=>(U (x+r)-U x)^3/3
    v 0 x*(dv+U x*v 1 x)+deriv Q s+deriv F x=(v 1 x)^2-(v 2 x)^2 := by
  intro U V v dv F Q
  have sm:=physicalKSHeightSlope_space_contDiff_four φ hφ ht
  have vd (i : ℕ) (hi : i<4) (y : ℝ) : HasDerivAt (V i) (V (i+1) y) y:=by
    simpa only [V,iteratedDeriv_succ] using (sm.differentiable_iteratedDeriv i (by exact_mod_cast hi) y).hasDerivAt
  have d (i : ℕ) (hi : i<4) : HasDerivAt (v i) (v (i+1) x) x:=by
    simpa only [v,mul_one,id_eq,Function.comp_def,Pi.sub_def] using ((vd i hi (x+s)).comp x ((hasDerivAt_id x).add_const s)).sub (vd i hi x)
  have raw:=((hasDerivAt_physicalKSHeightSlope_PDE φ hφ ht (x+s)).sub (hasDerivAt_physicalKSHeightSlope_PDE φ hφ ht x)).deriv
  have time : dv=(-(V 4 (x+s))-V 2 (x+s)-U (x+s)*V 1 (x+s))-(-(V 4 x)-V 2 x-U x*V 1 x):=by simpa only [dv,V,U,iteratedDeriv_one,Pi.sub_def] using raw
  have j:=((d 0 (by decide)).mul ((d 1 (by decide)).add (d 3 (by decide)))).sub ((d 1 (by decide)).mul (d 2 (by decide)))
  have flux : deriv F x=v 1 x*(v 1 x+v 3 x)+v 0 x*(v 2 x+v 4 x)-
    (v 2 x*v 2 x+v 1 x*v 3 x):=by simpa only [F,Pi.add_def,Pi.mul_def,Pi.sub_def,mul_comm,add_comm] using j.deriv
  have dj:=(((vd 0 (by decide) (x+s)).comp s ((hasDerivAt_id s).const_add x)).sub_const (U x))
  have cubic : deriv Q s=(U (x+s)-U x)^2*V 1 (x+s):=by
    have H:=((dj.pow 3).div_const 3).deriv
    change deriv Q s=_ at H
    rw [H]
    simp only [V,iteratedDeriv_zero,mul_one,Function.comp_apply]
    ring
  rw [time,flux,cubic]
  simp only [v,V,iteratedDeriv_zero]
  ring
end KS.Stability
