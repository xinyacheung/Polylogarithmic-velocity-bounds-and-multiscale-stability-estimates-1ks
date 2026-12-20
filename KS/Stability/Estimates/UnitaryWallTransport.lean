import KS.Stability.Estimates.WeakClampedFlux
open Set MeasureTheory
open scoped ContDiff
namespace KS.Stability

/-- Symmetric part of transport after the unitary pullback
P(x) ↦ √d P(l+d y). Translation and dilation speeds both cancel
when the two tests have zero trace on the physical walls. -/
theorem unitary_wall_transport (l d v e : ℝ) (hd : 0 < d)
    (U f g : ℝ → ℝ) (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (h₀ : f 0*g 0=0) (h₁ : f 1*g 1=0) :
    let b := fun y => (v+e*y-U (l+d*y))/d
    let A := fun y => b y*deriv f y+(e/(2*d))*f y
    let B := fun y => b y*deriv g y+(e/(2*d))*g y
    (∫ y in (0:ℝ)..1,(A y*g y+f y*B y)) =
      ∫ y in (0:ℝ)..1,deriv U (l+d*y)*f y*g y := by
  intro b A B
  let c := fun y => l+d*y
  let j := fun y => A y*g y+f y*B y
  let k := fun y => deriv U (c y)*f y*g y
  let F := fun y => b y*(f y*g y)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hb : Continuous b := by dsimp [b]; exact ((continuous_const.add (continuous_const.mul continuous_id)).sub (hU.continuous.comp hc)).div_const d
  have hdf := hf.continuous_deriv (by decide)
  have hdg := hg.continuous_deriv (by decide)
  have hdu := hU.continuous_deriv (by decide)
  have hj : Continuous j := by dsimp only [j,A,B]; fun_prop
  have hk : Continuous k := ((hdu.comp hc).mul hf.continuous).mul hg.continuous
  have hder (y : ℝ) : HasDerivAt F (j y-k y) y := by
    have hc' : HasDerivAt c d y := by simpa [c] using (((hasDerivAt_id y).const_mul d).const_add l)
    have h₁ := ((hU.differentiable (by decide) _).hasDerivAt.comp y hc')
    have h₂ : HasDerivAt b ((e-deriv U (c y)*d)/d) y := by
      simpa only [b,c,Function.comp_def,Pi.div_def,Pi.sub_def,id_eq,mul_one] using
        (((((hasDerivAt_id y).const_mul e).const_add v).sub h₁).div_const d)
    have h := h₂.mul (((hf.differentiable (by decide) y).hasDerivAt).mul ((hg.differentiable (by decide) y).hasDerivAt))
    convert h using 1
    dsimp only [j,k,A,B,c,Pi.mul_apply]
    field_simp; ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun y _ => hder y)
    ((hj.sub hk).intervalIntegrable (μ := volume) 0 1)
  change (∫ y in (0:ℝ)..1,j y-k y)=F 1-F 0 at H
  rw [intervalIntegral.integral_sub (hj.intervalIntegrable ..) (hk.intervalIntegrable ..)] at H
  simp only [F,h₁,h₀,mul_zero,sub_zero] at H
  exact sub_eq_zero.mp H

end KS.Stability