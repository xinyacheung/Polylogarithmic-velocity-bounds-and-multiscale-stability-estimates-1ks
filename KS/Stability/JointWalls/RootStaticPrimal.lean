import KS.Stability.Clamped.GreenLinear
import KS.Stability.Clamped.ReverseOperator
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionDrift
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffFamily
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_static_primal_profile (l d : ℝ) (hd : 0<d) (U X : ℝ → ℝ) (hX : ContDiff ℝ 4 X) (y : ℝ) :
    pulledPrimal l d 0 0 U (fun v => X (l+d*v)) y =
      -iteratedDeriv 4 X (l+d*y)-iteratedDeriv 2 X (l+d*y)-U (l+d*y)*deriv X (l+d*y) := by
  let f := fun z => X (l+d*z)
  let W := fun z => X (z+l)
  have cW : ContDiff ℝ 4 W := hX.comp (by fun_prop)
  have sc (n : ℕ) (hn : n≤4) : iteratedDeriv n f y=d^n*iteratedDeriv n X (l+d*y) := by
    have same : f=fun z => W (d*z) := by funext z;dsimp [f,W];rw [add_comm]
    rw [same,iteratedDeriv_comp_const_mul (cW.of_le (show (n:ℕ∞ω)≤4 by exact_mod_cast hn)) d]
    dsimp only [W]
    rw [iteratedDeriv_comp_add_const,add_comm]
  have first := sc 1 (by decide)
  simp only [iteratedDeriv_one,pow_one] at first
  change -d⁻¹^4*iteratedDeriv 4 f y-d⁻¹^2*iteratedDeriv 2 f y+((0+0*y-U (l+d*y))/d)*deriv f y+0/(2*d)*f y=_
  rw [sc 4 le_rfl,sc 2 (by decide),first]
  field_simp [hd.ne']
  ring

/-- On the fixed physical box [-3R,3R] the real regularized cutoff
primitive is an actual clamped C⁴ test, and its pulled generator leaves
exactly the same two residuals measured by the spacetime bound. -/
theorem IsPhysicalLinearizedHeight.root_static_primal (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0<s) (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (realρ : ∀ y,(ρ y).im=0) (t : TimeInterval T)
    (R : ℝ) (hR : 0<R) :
    let a := (s:ℝ)+t.val
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) a
    let U := physicalKSHeightSlope φ hφ a
    let χ := physicalLinearizedHeightCutoff R
    let X := fun y => χ y*V y
    let z := fun y => ((h1D1 (P t)) y).re
    let x := fun y => -3*R+(6*R)*y
    let f := fun y => X (x y)
    ∃ q : CellL2,ClampedRep q f ∧ ContDiff ℝ 4 f ∧ ∀ y,
      χ (x y)*(linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ (x y)) t).re =
        pulledPrimal (-3*R) (6*R) 0 0 U f y+
          (χ (x y)*centeredLinearizedHeightDriftError ρ U z (x y)+linearizedHeightCutoffSource χ V U (x y)) := by
  intro a V U χ X z x f
  have smχ := physicalLinearizedHeightCutoff_smooth R
  have cV : ContDiff ℝ 4 V := hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hc t
  have cX : ContDiff ℝ 4 X := smχ.mul cV
  have cx : ContDiff ℝ 4 x := by dsimp [x];fun_prop
  have cf : ContDiff ℝ 4 f := cX.comp cx
  let q := cellRestrict (⟨f,cf.continuous⟩ : C(ℝ,ℝ))
  have vanish (y : ℝ) (outside : 2*R < |x y|) : f y=0 ∧ deriv f y=0 := by
    have geom := (physicalLinearizedHeightCutoff_geometry hR (x y)).2.2.2 outside
    have cz : χ (x y)=0 := by simpa only [iteratedDeriv_zero] using geom 0
    have cd : deriv χ (x y)=0 := by simpa only [iteratedDeriv_one] using geom 1
    have hX' := ((smχ.differentiable (by norm_num) (x y)).hasDerivAt.fun_mul
      (cV.differentiable (by norm_num) (x y)).hasDerivAt).comp y (cx.differentiable (by norm_num) y).hasDerivAt
    refine ⟨by change χ (x y)*V (x y)=0;rw [cz,zero_mul],?_⟩
    change deriv (fun z => (fun b => χ b*V b) (x z)) y=0
    change deriv (physicalLinearizedHeightCutoff R) (x y)=0 at cd
    change physicalLinearizedHeightCutoff R (x y)=0 at cz
    simpa only [χ,Function.comp_def,cd,cz,zero_mul,add_zero] using hX'.deriv
  have va := vanish 0 (by dsimp [x];rw [mul_zero,add_zero,abs_of_neg (by linarith : -3*R<0)];linarith)
  have vb := vanish 1 (by dsimp [x];rw [mul_one,abs_of_pos (by linarith : 0< -3*R+6*R)];linarith)
  refine ⟨q,⟨cf.of_le (by norm_num),va.1,vb.1,va.2,vb.2,(cell_restrict_ae (⟨f,cf.continuous⟩ : C(ℝ,ℝ))).symm⟩,cf,?_⟩
  intro y
  have phys := hP.regularized_cutoff_RHS φ hφ s T hs P₀ P ρ hc realρ χ (smχ.of_le (by norm_num)) t (x y)
  have act := joint_wall_static_primal_profile (-3*R) (6*R) (by linarith) U X cX y
  change pulledPrimal (-3*R) (6*R) 0 0 U f y= -iteratedDeriv 4 X (x y)-iteratedDeriv 2 X (x y)-U (x y)*deriv X (x y) at act
  rw [act]
  exact phys
end KS.Stability