import KS.Stability.Estimates.UnitaryWallTransport
open Set MeasureTheory
open scoped ContDiff
namespace KS.Stability

/-- Uniform coercivity on one pulled physical slice. The two wall velocities
may be arbitrarily large, and the dissipation retains its physical scaling. -/
theorem clamped_slice_energy (l d v e M : ℝ) (hd : 0 < d)
    (U f : ℝ → ℝ) (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f)
    (h₀ : f 0=0) (h₁ : f 1=0) (hM : ∀ y ∈ Icc (0:ℝ) 1, deriv U (l+d*y) ≤ M) :
    let a := d⁻¹^2
    let b := fun y => (v+e*y-U (l+d*y))/d
    let J := fun y => -a^2*(iteratedDeriv 2 f y)^2 + a*(deriv f y)^2 +
      (b y*deriv f y+(e/(2*d))*f y)*f y
    (∫ y in (0:ℝ)..1,J y) ≤ ∫ y in (0:ℝ)..1,
      (1+M)/2*(f y)^2-a^2/2*(iteratedDeriv 2 f y)^2 := by
  intro a b J
  let c := fun y => l+d*y
  let g := deriv f
  let h := iteratedDeriv 2 f
  let F := fun y => a*g y*f y + b y*(f y)^2/2
  let D := fun y => a*(h y*f y+g y*g y) +
    ((e-deriv U (c y)*d)/d)*(f y)^2/2 + b y*f y*g y
  let K := fun y => (1+M)/2*(f y)^2-a^2/2*(h y)^2
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hb : Continuous b := ((continuous_const.add (continuous_const.mul continuous_id)).sub (hU.continuous.comp hc)).div_const d
  have hg : Continuous g := hf.continuous_deriv (by decide)
  have hh : Continuous h := hf.continuous_iteratedDeriv' 2
  have hu := (hU.continuous_deriv (by decide)).comp hc
  have hfc := hf.continuous
  have hJ : Continuous J := by dsimp only [J]; change Continuous (fun y => -a^2*(h y)^2+a*(g y)^2+(b y*g y+(e/(2*d))*f y)*f y); fun_prop
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hK : Continuous K := by dsimp only [K]; fun_prop
  have H (y : ℝ) : HasDerivAt F (D y) y := by
    have hc' : HasDerivAt c d y := by simpa [c] using (((hasDerivAt_id y).const_mul d).const_add l)
    have hcomp := ((hU.differentiable (by decide) _).hasDerivAt.comp y hc')
    have hb' : HasDerivAt b ((e-deriv U (c y)*d)/d) y := by
      simpa only [b,c,Function.comp_def,Pi.div_def,Pi.sub_def,id_eq,mul_one] using
        (((((hasDerivAt_id y).const_mul e).const_add v).sub hcomp).div_const d)
    have hf' : HasDerivAt f (g y) y := (hf.differentiable (by decide) y).hasDerivAt
    have hg' : HasDerivAt g (h y) y := by
      simpa [h,g,iteratedDeriv_succ] using ((hf.differentiable_deriv_two y).hasDerivAt)
    convert (((hg'.const_mul a).mul hf').add ((hb'.mul (hf'.pow 2)).div_const 2)) using 1
    simp only [D,Pi.pow_apply]; ring
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun y _ => H y)
    (hD.intervalIntegrable (μ := volume) 0 1)
  simp [F,h₀,h₁] at hF
  have Hp (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : J y ≤ K y+D y := by
    have hby := hM y hy
    change deriv U (c y) ≤ M at hby
    change -a^2*(h y)^2 + a*(g y)^2 + (b y*g y+(e/(2*d))*f y)*f y ≤ _
    dsimp only [K,D]
    have hi : e/(2*d) = (e/d)/2 := by ring
    have hi' : (e-deriv U (c y)*d)/d = e/d-deriv U (c y) := by field_simp
    rw [hi,hi']
    nlinarith [sq_nonneg (a*h y+f y), mul_nonneg (sub_nonneg.mpr hby) (sq_nonneg (f y))]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) (by norm_num)
    (hJ.intervalIntegrable ..) ((hK.add hD).intervalIntegrable ..) Hp
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add (hK.intervalIntegrable ..) (hD.intervalIntegrable ..),hF,add_zero] at hi
  exact hi

end KS.Stability
