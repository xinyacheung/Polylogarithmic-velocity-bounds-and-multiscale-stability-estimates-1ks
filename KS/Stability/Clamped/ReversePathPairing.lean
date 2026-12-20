import KS.Stability.Clamped.ReverseApproximation
import KS.Stability.Clamped.ReverseWeakEquation
import KS.Stability.Clamped.SmoothDense
import KS.Stability.Clamped.UniformTests
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0} {d : C(TimeInterval T,ℝ)} {hd : ∀ t,0<d t}
  {U : C(TimeInterval T × ℝ,ℝ)} {v e M : ℝ} {f : CellL2}

theorem ReverseApproximation.uniform_mass (A : ReverseApproximation d hd U v e M f) :
    ∃ B : ℝ,0 ≤ B ∧ (∀ t,‖A.trace t‖ ≤ B) ∧ ∀ S,∀ t : TimeInterval T,‖(A.sectionPath S).path t.val‖ ≤ B := by
  let K := max (1+M) 0*T.val
  let B := Real.sqrt (Real.exp K*‖f‖^2)
  have hk (t : TimeInterval T) : (1+M)*t.val ≤ K := mul_le_mul (le_max_left ..) t.property.2 t.property.1 (le_max_right ..)
  refine ⟨B,Real.sqrt_nonneg _,fun t => (A.bound t).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hk t)) (sq_nonneg _))),?_⟩
  intro S t
  have hp : 0 ≤ ∫ r in (0:ℝ)..t.val,Real.exp (-(1+M)*r)*sectionDiss (A.sectionPath S) (d.comp (timeReverse T)) r :=
    intervalIntegral.integral_nonneg t.property.1 (fun r _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _))))
  have H := (le_add_of_nonneg_right hp).trans (A.energy S t)
  have HH := mul_le_mul_of_nonneg_left H (Real.exp_pos ((1+M)*t.val)).le
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hk t)) (sq_nonneg _))
  simpa only [← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul] using HH

theorem reverse_section_test_derivative (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l : C(TimeInterval T,ℝ))
    (A : ReverseApproximation d hd (pulledPhysicalSlope φ hφ s hs l d) v e M f)
    (x : CellL2) (g : ℝ → ℝ) (hg : ClampedRep x g) (hg4 : ContDiff ℝ 4 g)
    (G : C(TimeInterval T,CellL2)) (hG : ∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure]
      pulledPrimal (l (timeReverse T t)) (d (timeReverse T t)) v e (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)) g) :
    ∀ᶠ S : TestFamily in (testFilter : Filter TestFamily),∀ t : TimeInterval T,
      HasDerivAt (fun r => inner ℝ ((A.sectionPath S).path r) x)
        (inner ℝ ((A.sectionPath S).path t.val) (G t)) t.val := by
  let u : clampedSubspace := ⟨x,g,hg⟩
  have H : ∀ᶠ S : TestFamily in (testFilter : Filter TestFamily),u ∈ S :=
    (Ultrafilter.of_le atTop) (eventually_finset_mem_atTop u)
  filter_upwards [H] with S hS
  obtain ⟨w,hw⟩ := A.includes S u hS
  intro t
  let P := A.sectionPath S
  have h := reverse_section_weak_equation φ hφ s hs l d hd v e P (A.ode S) x g hg hg4 w hw t
  have hp := section_combination_rep P.z P.b P.rep (P.X t.val)
  have eqn : inner ℝ (P.path t.val) (G t) = _ := cell_inner_from_reps hp.2.2.2.2.2 (hG t).symm
  exact h.congr_deriv eqn.symm

end KS.Stability