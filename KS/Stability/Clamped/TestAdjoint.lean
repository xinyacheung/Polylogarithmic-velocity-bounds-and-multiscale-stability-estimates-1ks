import KS.Stability.Clamped.PhysicalEnergy
open Set MeasureTheory
open scoped ContDiff
namespace KS.Stability

/-- Twice integrate the biharmonic test and once the drift. This identifies
the adjoint on smooth tests using both true traces of the finite field. -/
theorem clamped_test_adjoint (l d v e : ℝ) (hd : 0 < d)
    (U f g : ℝ → ℝ) (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 4 g)
    (h₀ : f 0=0) (h₁ : f 1=0) (hf₀ : deriv f 0=0) (hf₁ : deriv f 1=0) :
    let b := fun y => (v+e*y-U (l+d*y))/d
    (∫ y in (0:ℝ)..1,-d⁻¹^4*iteratedDeriv 2 f y*iteratedDeriv 2 g y+
      d⁻¹^2*deriv f y*deriv g y+(b y*deriv f y+(e/(2*d))*f y)*g y) =
    ∫ y in (0:ℝ)..1,f y*(-d⁻¹^4*iteratedDeriv 4 g y-d⁻¹^2*iteratedDeriv 2 g y-
      b y*deriv g y+(deriv U (l+d*y)-e/(2*d))*g y) := by
  intro b
  let c := fun y => l+d*y
  let A := fun y => -d⁻¹^4*iteratedDeriv 2 f y*iteratedDeriv 2 g y+
    d⁻¹^2*deriv f y*deriv g y+(b y*deriv f y+(e/(2*d))*f y)*g y
  let B := fun y => f y*(-d⁻¹^4*iteratedDeriv 4 g y-d⁻¹^2*iteratedDeriv 2 g y-
    b y*deriv g y+(deriv U (c y)-e/(2*d))*g y)
  let F := fun y => -d⁻¹^4*(deriv f y*iteratedDeriv 2 g y-f y*iteratedDeriv 3 g y)+
    d⁻¹^2*(f y*deriv g y)+b y*(f y*g y)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hb : Continuous b := ((continuous_const.add (continuous_const.mul continuous_id)).sub (hU.continuous.comp hc)).div_const d
  have hcU := (hU.continuous_deriv (by decide)).comp hc
  have H (m : ℕ) (hm : m ≤ 4) := hg.continuous_iteratedDeriv m (by exact_mod_cast hm)
  have C₂ := H 2 (by decide); have C₄ := H 4 (by decide)
  have Cg := hg.continuous; have Cg₁ := hg.continuous_deriv (by decide)
  have Cf := hf.continuous; have Cf₁ := hf.continuous_deriv (by decide)
  have Cf₂ := hf.continuous_iteratedDeriv' 2
  have hA : Continuous A := by dsimp only [A]; fun_prop
  have hB : Continuous B := by dsimp only [B]; fun_prop
  have hdF (y : ℝ) : HasDerivAt F (A y-B y) y := by
    have hc' : HasDerivAt c d y := by simpa [c] using (((hasDerivAt_id y).const_mul d).const_add l)
    have hcomp := ((hU.differentiable (by decide) _).hasDerivAt.comp y hc')
    have hb' : HasDerivAt b ((e-deriv U (c y)*d)/d) y := by
      simpa only [b,c,Function.comp_def,Pi.div_def,Pi.sub_def,id_eq,mul_one] using
        (((((hasDerivAt_id y).const_mul e).const_add v).sub hcomp).div_const d)
    have df := (hf.differentiable (by decide) y).hasDerivAt
    have dg := (hg.differentiable (by decide) y).hasDerivAt
    have D (m : ℕ) (hm : m < 4) : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m+1) g y) y := by
      rw [iteratedDeriv_succ]; exact ((hg.differentiable_iteratedDeriv m (by exact_mod_cast hm)) y).hasDerivAt
    have df₁ : HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
      simpa [iteratedDeriv_succ] using (hf.differentiable_deriv_two y).hasDerivAt
    have dg₁ : HasDerivAt (deriv g) (iteratedDeriv 2 g y) y := by simpa using D 1 (by decide)
    have HH := (((((df₁.mul (D 2 (by decide))).sub (df.mul (D 3 (by decide)))).const_mul (-d⁻¹^4)).add
      ((df.mul dg₁).const_mul (d⁻¹^2))).add (hb'.mul (df.mul dg)))
    convert HH using 1
    dsimp only [A,B,Pi.sub_apply,Pi.mul_apply]; field_simp; ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun y _ => hdF y)
    ((hA.sub hB).intervalIntegrable (μ := volume) 0 1)
  change (∫ y in (0:ℝ)..1,A y-B y)=F 1-F 0 at he
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable ..) (hB.intervalIntegrable ..)] at he
  simpa only [F,h₀,h₁,hf₀,hf₁,zero_mul,sub_self,mul_zero,add_zero,sub_eq_zero] using he

end KS.Stability