import KS.Stability.Reverse.JointUniformCoreDefect
import Mathlib.Analysis.Calculus.FDeriv.Measurable
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Uniform closeness of the three scaled coefficients controls the actual signed
quadratic-form defect against the same physical H² test. -/
theorem reverse_joint_matched_form_continuity (F d₄ d₂ d₀ : ℝ → ℝ) (k H ξ δ : ℝ)
    (kp : 0<k) (hh : 1≤H) (dp : 0≤δ)
    (m₄ : Measurable d₄) (m₂ : Measurable d₂) (m₀ : Measurable d₀) (cf : Continuous F) :
    let l := ξ-H/k
    let u := ξ+H/k
    AbsolutelyContinuousOnInterval F l u → AbsolutelyContinuousOnInterval (deriv F) l u →
    IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u →
    (∀ x∈Icc l u,|d₄ x|≤δ ∧ |d₂ x|≤δ*k^2 ∧ |d₀ x|≤δ*k^4) →
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    let J := fun x => d₄ x*(deriv (deriv F) x)^2+d₂ x*(deriv F x)^2+d₀ x*(F x)^2
    IntervalIntegrable J volume l u ∧ |∫ x in l..u,J x|≤
      17*H^4*δ*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) := by
  intro l u af ad iq matchJ E J
  have Hk : 0≤H/k := div_nonneg (zero_le_one.trans hh) kp.le
  have lu : l≤u := by dsimp only [l,u]; linarith
  let R := fun x => k^4*(F x)^2+k^2*(deriv F x)^2
  let B := fun x => δ*((deriv (deriv F) x)^2+R x)
  have ir : IntervalIntegrable R volume l u :=
    ((af.continuousOn.pow 2).intervalIntegrable.const_mul (k^4)).add ((ad.continuousOn.pow 2).intervalIntegrable.const_mul (k^2))
  have ib : IntervalIntegrable B volume l u := (iq.add ir).const_mul δ
  have mj : Measurable J := ((m₄.mul ((measurable_deriv _).pow_const 2)).add
    (m₂.mul ((measurable_deriv _).pow_const 2))).add (m₀.mul (cf.measurable.pow_const 2))
  have h (x : ℝ) (hx : x∈Icc l u) : |J x|≤B x := by
    obtain ⟨h₄,h₂,h₀⟩ := matchJ x hx
    dsimp only [J,B,R]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    simp only [abs_mul,abs_of_nonneg (sq_nonneg (deriv (deriv F) x)),abs_of_nonneg (sq_nonneg (deriv F x)),abs_of_nonneg (sq_nonneg (F x))]
    linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg (deriv (deriv F) x)),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (deriv F x)),mul_le_mul_of_nonneg_right h₀ (sq_nonneg (F x))]
  have ij : IntervalIntegrable J volume l u := ib.mono_fun' mj.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    simpa only [Real.norm_eq_abs] using h x (by rw [uIoc_of_le lu] at hx; exact ⟨hx.1.le,hx.2⟩))
  have P := intervalIntegral.integral_mono_on lu ij ib (fun x hx => (le_abs_self _).trans (h x hx))
  have N := intervalIntegral.integral_mono_on lu ij.neg ib (fun x hx => (neg_le_abs _).trans (h x hx))
  change (∫ x in l..u,-J x)≤∫ x in l..u,B x at N
  rw [intervalIntegral.integral_neg] at N
  have Q : |∫ x in l..u,J x|≤∫ x in l..u,B x := abs_le.mpr ⟨neg_le.mp N,P⟩
  have C := reverse_joint_uniform_core_defect F k H ξ kp hh af ad iq
  change E+(∫ x in l..u,R x)≤17*H^4*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) at C
  have b : (∫ x in l..u,B x)=δ*(E+(∫ x in l..u,R x)) := by
    dsimp only [B,E]; rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add iq ir]
  rw [b] at Q
  exact ⟨ij,by linarith only [Q,mul_le_mul_of_nonneg_left C dp]⟩
end KS.Stability
