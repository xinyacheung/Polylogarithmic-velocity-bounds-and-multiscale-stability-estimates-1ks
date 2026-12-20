import KS.Stability.Reverse.JointActualPhaseValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- At fixed actual sampling centre and amplitude, minimization in the
finite phase alone gives the signed orthogonality used by the curvature
comparison. The cutoff stays fixed under this variation. -/
theorem reverse_joint_finite_phase_orthogonality (u Φ χ : ℝ → ℝ)
    (cu : Continuous u) (cf : ContDiff ℝ 1 Φ) (cw : Continuous χ)
    (compact : HasCompactSupport χ) {B : ℝ} (bp : 0≤B)
    (cap : ∀ x,|Φ x|≤B ∧ |deriv Φ x|≤B) {s : ℝ}
    (phase : IsLocalMin (fun q => ∫ y,χ y*(u y-Φ (y-q))^2) s) :
    (∫ y,(u y-Φ (y-s))*(χ y*deriv Φ (y-s)))=0 := by
  let F := fun q y => χ y*(u y-Φ (y-q))^2
  let D := fun q y => 2*((u y-Φ (y-q))*(χ y*deriv Φ (y-q)))
  let bound := fun y => 2*((|u y|+B)*(|χ y| *B))
  have Cφ := cf.continuous
  have Cφ' : Continuous (deriv Φ) := (show ContDiff ℝ 0 (deriv Φ) from cf.deriv').continuous
  have cF (q : ℝ) : Continuous (F q) :=
    cw.mul ((cu.sub (Cφ.comp (continuous_id.sub continuous_const))).pow 2)
  have cD (q : ℝ) : Continuous (D q) :=
    continuous_const.mul ((cu.sub (Cφ.comp (continuous_id.sub continuous_const))).mul
      (cw.mul (Cφ'.comp (continuous_id.sub continuous_const))))
  have cB : Continuous bound := continuous_const.mul ((cu.abs.add continuous_const).mul (cw.abs.mul continuous_const))
  have iF : Integrable (F s) := (cF s).integrable_of_hasCompactSupport (compact.mul_right (f':=fun y => (u y-Φ (y-s))^2))
  have compactB : HasCompactSupport bound := ((compact.abs.mul_right (f':=fun _ => B)).mul_left (f:=fun y => |u y|+B)).mul_left (f:=fun _ => 2)
  have derivs (q y : ℝ) : HasDerivAt (fun v => F v y) (D q y) q := by
    have U := ((cf.differentiable (by decide) (y-q)).hasDerivAt).comp q ((hasDerivAt_id q).const_sub y)
    have V := (((U.const_sub (u y)).pow 2).const_mul (χ y))
    convert V using 1 <;> simp only [F,D,Pi.pow_apply,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]; ring
  have dom (q y : ℝ) : ‖D q y‖≤bound y := by
    rw [Real.norm_eq_abs]
    simp only [D,bound,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have p : |u y-Φ (y-q)|≤|u y|+B := (abs_sub _ _).trans (add_le_add le_rfl (cap (y-q)).1)
    have z := mul_le_mul_of_nonneg_left (cap (y-q)).2 (abs_nonneg (χ y))
    nlinarith only [mul_le_mul p z (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (abs_nonneg _) bp)]
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=bound)
    (s:=Set.univ) (Filter.univ_mem) (Eventually.of_forall (fun q => (cF q).aestronglyMeasurable))
    iF (cD s).aestronglyMeasurable (Eventually.of_forall (fun y q _ => dom q y))
    (cB.integrable_of_hasCompactSupport compactB) (Eventually.of_forall (fun y q _ => derivs q y))).2
  have Z := phase.hasDerivAt_eq_zero H
  dsimp only [D] at Z
  rw [integral_const_mul] at Z
  linarith
end KS.Stability



