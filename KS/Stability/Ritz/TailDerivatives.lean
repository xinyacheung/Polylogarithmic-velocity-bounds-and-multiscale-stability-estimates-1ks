import KS.Stability.Ritz.TriangleKernel
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
private theorem tail_deriv (f : ℝ→ℝ) (cf : Continuous f) (hi : IntegrableOn f (Ioi 0))
    {s : ℝ} (sp : 0<s) : HasDerivAt (fun t=>∫ x in Ici t,f x) (-f s) s:=by
  have P:=intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable (0:ℝ) s)
    cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have c:=(P.const_sub (∫ x in Ioi (0:ℝ),f x))
  apply c.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds sp] with x hx
  rw [integral_Ici_eq_integral_Ioi]
  have h:=intervalIntegral.integral_Ioi_sub_Ioi hi (le_of_lt hx)
  linarith only [h]
/-- The actual half-line tail moments are differentiable at every positive
point; their derivatives account for the diagonal trace of D. -/
theorem shock_ritz_tail_derivatives (V D : ℝ→ℝ) (cv : Continuous V) (cd : Continuous D)
    (v0 : IntegrableOn V (Ioi 0)) (v1 : IntegrableOn (fun x=>x*V x) (Ioi 0))
    (v2 : IntegrableOn (fun x=>x^2*V x) (Ioi 0)) (d0 : IntegrableOn D (Ioi 0))
    {s : ℝ} (sp : 0<s) :
    let T0:=fun t=>(∫ x in Ici t,V x*(x-t)^2)+∫ x in Ici t,D x
    let T1:=fun t=>∫ x in Ici t,V x*(x-t)
    let TV:=fun t=>∫ x in Ici t,V x
    HasDerivAt T0 (-(2*T1 s+D s)) s ∧ HasDerivAt T1 (-TV s) s := by
  intro T0 T1 TV
  let M:=fun (j : ℕ) t=>∫ x in Ici t,x^j*V x
  let N:=fun t=>∫ x in Ici t,D x
  have M0 : HasDerivAt TV (-V s) s:=tail_deriv V cv v0 sp
  have M1 : HasDerivAt (M 1) (-(s*V s)) s:=by
    simpa only [M,pow_one] using tail_deriv (fun x=>x*V x) (continuous_id.mul cv) v1 sp
  have M2 : HasDerivAt (M 2) (-(s^2*V s)) s:=tail_deriv _ ((continuous_id.pow 2).mul cv) v2 sp
  have N0 : HasDerivAt N (-D s) s:=tail_deriv D cd d0 sp
  have forms (x : ℝ) (xp : 0<x) :
      T1 x=M 1 x-x*TV x ∧ T0 x=M 2 x-2*x*M 1 x+x^2*TV x+N x:=by
    have mem : Ici x⊆Ioi (0:ℝ):=fun _ h=>xp.trans_le h
    have A:=v0.mono_set mem
    have B:=v1.mono_set mem
    have C:=v2.mono_set mem
    have p : (fun y=>V y*(y-x))=fun y=>y*V y-x*V y:=by funext y;ring
    have q : (fun y=>V y*(y-x)^2)=fun y=>y^2*V y-(2*x)*(y*V y)+x^2*V y:=by funext y;ring
    have IC : Integrable (fun y=>y^2*V y-(2*x)*(y*V y)) (volume.restrict (Ici x)):=Integrable.sub C (B.const_mul (2*x))
    dsimp only [T1,T0,M,N,TV,pow_one]
    rw [p,q,integral_sub B (A.const_mul x),integral_add IC (A.const_mul (x^2)),
      integral_sub C (B.const_mul (2*x)),integral_const_mul,integral_const_mul,integral_const_mul]
    simp only [pow_one,and_self]
  have d1:=M1.sub ((hasDerivAt_id s).mul M0)
  have d2:=((M2.sub (((hasDerivAt_id s).const_mul 2).mul M1)).add (((hasDerivAt_id s).pow 2).mul M0)).add N0
  have good : ∀ᶠ x in 𝓝 s,0<x:=Ioi_mem_nhds sp
  constructor
  · convert d2.congr_of_eventuallyEq (good.mono (fun x hx=>(forms x hx).2)) using 1
    rw [(forms s sp).1];simp only [Pi.pow_apply,id_eq];ring
  · convert d1.congr_of_eventuallyEq (good.mono (fun x hx=>(forms x hx).1)) using 1
    simp only [id_eq];ring
end KS.Stability
