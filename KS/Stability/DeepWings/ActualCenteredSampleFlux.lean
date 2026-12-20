import KS.Stability.Reverse.JointFlankMoments
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Center the true conservative flank sample at its own value. The
quadratic term involves the actual wing variance, while the linear
terms retain their sign and are eligible for height-deficit transfer. -/
theorem actual_deep_wing_centered_sample_flux (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ) (hr : r≠0) {t : ℝ} (tp : 0<t)
    (x speed : ℝ) :
    let ρ := physicalFlankKernel r hr
    let U := physicalKSHeightSlope φ hφ t
    let V := fun t => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x) t
    let Vx := fun z => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ z) t
    let s := V t
    let k := fun j y => (iteratedDeriv j (ρ : ℝ → ℂ) (x-y)).re
    let d := fun y => U y-s
    deriv V t+speed*deriv Vx x =
      -(∫ y,k 4 y*d y)-(∫ y,k 2 y*d y)+(speed-s)*(∫ y,k 1 y*d y)-(∫ y,k 1 y*(d y)^2)/2 := by
  intro ρ U V Vx s k d
  let f := fun j y => k j y*U y
  have ki (n : ℕ) : Integrable (k n) := by
    let ψ := centeredLinearizedHeightKernel (schwartzDerivative n ρ) x
    refine (ψ.integrable (μ:=volume)).re.congr (Eventually.of_forall (fun y => ?_))
    change (centeredLinearizedHeightKernel (schwartzDerivative n ρ) x y).re=k n y
    rw [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe]
  have zero (n : ℕ) (np : 1≤n) : (∫ y,k n y)=0 := by
    simpa only [k,schwartzDerivative_coe] using reverse_joint_flank_jet_moment_zero ρ n np x
  have fi (n : ℕ) : Integrable (f n) := by
    let ψ := centeredLinearizedHeightKernel (schwartzDerivative n ρ) x
    have H := integrable_schwartz_mul_L2 ψ (h1D1 (globalHeightTimeExtend φ hφ t))
    refine ((H.re).const_mul 2).congr ?_
    filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ tp] with y hy
    let u := h1D1 (globalHeightTimeExtend φ hφ t)
    change U y=2*(u y).re ∧ (u y).im=0 at hy
    change 2*(ψ y*u y).re=f n y
    rw [Complex.mul_re,hy.2,mul_zero,sub_zero]
    change 2*((centeredLinearizedHeightKernel (schwartzDerivative n ρ) x y).re*(u y).re)=_
    rw [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe]
    dsimp only [f,k]
    rw [hy.1]
    ring
  have shift (n : ℕ) (np : 1≤n) : (∫ y,k n y*d y)=∫ y,f n y := by
    have eq (y : ℝ) : k n y*d y=f n y-s*k n y := by dsimp only [d,f]; ring
    simp_rw [eq]
    rw [integral_sub (fi n) ((ki n).const_mul s),integral_const_mul,zero n np,mul_zero,sub_zero]
  let q := fun y => k 1 y
  have quad : Integrable (fun y => q y*(U y)^2) := by
    let ψ := centeredLinearizedHeightKernel (schwartzDerivative 1 ρ) x
    let u := h1D1 (globalHeightTimeExtend φ hφ t)
    have I := integrable_schwartz_mul_L1 ψ (productL1 u u)
    have H : Integrable (fun y => (ψ y).re*(U y)^2) := by
      refine (I.re.const_mul 4).congr ?_
      filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ tp,coeFn_productL1 u u] with y hy hprod
      change U y=2*(u y).re ∧ (u y).im=0 at hy
      change 4*(ψ y*(productL1 u u y)).re=(ψ y).re*(U y)^2
      rw [hprod,Complex.mul_re,Complex.mul_re,Complex.mul_im,hy.1,hy.2]
      ring
    refine H.congr (Eventually.of_forall (fun y => ?_))
    change (centeredLinearizedHeightKernel (schwartzDerivative 1 ρ) x y).re*(U y)^2=q y*(U y)^2
    rw [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe]
  have eqd (y : ℝ) : q y*(d y)^2=q y*(U y)^2-(2*s)*f 1 y+s^2*q y := by
    dsimp only [q,d,f]
    ring
  have centered : (∫ y,q y*(d y)^2)= (∫ y,q y*(U y)^2)-(2*s)*(∫ y,f 1 y) := by
    simp_rw [eqd]
    have I := quad.sub ((fi 1).const_mul (2*s))
    change (∫ y, ((fun z => q z*(U z)^2) - (fun z => (2*s)*f 1 z)) y+s^2*k 1 y)=_
    rw [integral_add I ((ki 1).const_mul (s^2))]
    change (∫ y,q y*(U y)^2-(2*s)*f 1 y)+(∫ y,s^2*k 1 y)=_
    rw [integral_sub quad ((fi 1).const_mul (2*s)),
      integral_const_mul,integral_const_mul,show (∫ y,q y)=0 from zero 1 (by decide),mul_zero,add_zero]
  have he : deriv V t=-(∫ y,f 4 y)-(∫ y,f 2 y)-(∫ y,q y*(U y)^2)/2 := by
    rw [(physicalKSFlankSample_centered_time_deriv φ hφ ρ x tp).deriv]
    simp_rw [Complex.sub_re,Complex.neg_re,sub_mul,neg_mul]
    simp only [← iteratedDeriv_one (f := (ρ : ℝ → ℂ))]
    change (∫ y,-f 4 y-f 2 y)-(∫ y,q y*(U y)^2)/2 = _
    have hi : Integrable (fun y => -f 4 y) := (fi 4).neg
    have H := integral_sub hi (fi 2)
    rw [show (∫ y,-f 4 y)=-(∫ y,f 4 y) from integral_neg _] at H
    exact congrArg (fun z : ℝ => z-(∫ y,q y*(U y)^2)/2) H
  have space : deriv Vx x=∫ y,f 1 y := by
    have H := congrFun (physicalKSFlankSample_spatial_jets φ hφ ρ
      (physicalFlankKernel_spec r hr).1 tp 1).2 x
    rw [iteratedDeriv_one] at H
    rw [H]
    change (∫ y,(centeredLinearizedHeightKernel (schwartzDerivative 1 ρ) x y).re*U y)=_
    simp only [centeredLinearizedHeightKernel_apply,schwartzDerivative_coe,f,k]
  rw [he,space,shift 4 (by norm_num),shift 2 (by norm_num),shift 1 (by norm_num)]
  change _=-(∫ y,f 4 y)-(∫ y,f 2 y)+(speed-s)*(∫ y,f 1 y)-(∫ y,q y*(d y)^2)/2
  rw [centered]
  ring

end KS.Stability
