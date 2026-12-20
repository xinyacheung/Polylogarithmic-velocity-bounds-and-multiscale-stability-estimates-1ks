import KS.Stability.Reverse.JointOddAffineCoefficient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set MeasureTheory
namespace KS.Stability

/-- Witnesses for values bounded by B in separated bins of width D with
a terminal gap s. The next derivative has witnesses in paired bins. -/
def shapeSamples (f : ℝ → ℝ) (N : ℕ) (l D s B : ℝ) : Prop :=
  ∀ i<N,∃ x∈Icc (l+i*D) (l+(i+1:ℕ)*D-s),|f x|≤B

theorem reverse_joint_shape_sample_pair {f : ℝ → ℝ} (df : Differentiable ℝ f)
    {N : ℕ} {l D s B : ℝ} (sp : 0<s) (b0 : 0≤B)
    (samples : shapeSamples f (2*N) l D s B) :
    shapeSamples (deriv f) N l (2*D) s (2*B/s) := by
  intro i hi
  obtain ⟨x,hx,bx⟩ := samples (2*i) (by omega)
  obtain ⟨y,hy,by'⟩ := samples (2*i+1) (by omega)
  rcases hx with ⟨xl,xu⟩
  rcases hy with ⟨yl,yu⟩
  push_cast at xl xu yl yu
  have gap : s≤y-x := by linarith only [xu,yl]
  have lt : x<y := by linarith
  obtain ⟨v,hv,mvt⟩ := exists_deriv_eq_slope f lt df.continuous.continuousOn df.differentiableOn
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · nlinarith only [xl,hv.1]
  · push_cast
    nlinarith only [yu,hv.2]
  · rw [mvt,abs_div,abs_of_pos (sub_pos.mpr lt)]
    apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add by' bx)) (sub_nonneg.mpr lt.le)).trans
    rw [←two_mul]
    exact div_le_div_of_nonneg_left (by positivity) sp gap

/-- An actual point with small height in each selected interval follows
directly from its integral of the square and continuity. -/
theorem reverse_joint_shape_sample_from_curvature (f : ℝ → ℝ) (cf : Continuous f)
    {l s E : ℝ} (sp : 0<s) (ep : 0≤E)
    (small : (∫ x in l..l+s,f x^2)≤s*E^2) :
    ∃ x∈Icc l (l+s),|f x|≤E := by
  have lu : l≤l+s := by linarith
  obtain ⟨z,hz,min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lu) (cf.pow 2).continuousOn
  refine ⟨z,hz,?_⟩
  have low := intervalIntegral.integral_mono_on lu
    (intervalIntegrable_const (μ:=volume) (a:=l) (b:=l+s) (c:=f z^2))
    ((cf.pow 2).intervalIntegrable l (l+s)) (fun x hx => min hx)
  simp only [intervalIntegral.integral_const,smul_eq_mul,Pi.pow_apply] at low
  have cmp : (f z)^2 ≤ E^2 := by
    apply le_of_mul_le_mul_left (a:=s) _ sp
    nlinarith only [low,small]
  exact (sq_le_sq.mp cmp).trans (by rw [abs_of_nonneg ep])
end KS.Stability


