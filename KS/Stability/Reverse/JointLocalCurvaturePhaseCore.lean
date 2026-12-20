import KS.Stability.Reverse.JointActualFlatSlope
import KS.Stability.Reverse.JointActualPhaseValue
open Set Filter MeasureTheory
namespace KS.Stability

/-- Curvature and a signed orthogonality restore the two affine modes of the
actual normalized discrepancy in the very same flat region. -/
theorem reverse_joint_local_curvature_phase_core (f w : ℝ → ℝ) (cf : ContDiff ℝ 2 f)
    {θ C T : ℝ} (tp : 0<θ) (t1 : θ≤1) (cp : 0≤C)
    (iw : Integrable w) (mw : Integrable (fun x => |x| *|w x|))
    (orth : (∫ x,f x*w x)=0) (den : 1≤|∫ x,w x|) :
    let L := θ⁻¹^2
    let P := ∫ x,|x| *|w x|
    (∀ x, |x|≤L ∨ w x≠0 → |f x|≤C/θ) → (∫ x in {x : ℝ | L < |x|}, |w x|)≤T*θ^2 →
    (∫ x in (-L)..L,(deriv (deriv f) x)^2)≤C^2*θ^30 →
    ∀ x∈Icc (-L) L, |deriv f x|≤3*C*θ ∧
      |f x|≤C*θ*(3*P+2*T+3*|x|) := by
  intro L P height tail curv
  have lp : 0<L := by dsimp [L]; positivity
  have lu : -L<L := by linarith
  have h := reverse_joint_actual_flat_slope f cf lu (height _ (.inl (by rw [abs_neg,abs_of_pos lp]))) (height _ (.inl (by rw [abs_of_pos lp])))
  have fsmall (x : ℝ) (hx : x∈Icc (-L) L) : |deriv f x|≤3*C*θ := by
    have H := h x hx
    have c := mul_le_mul_of_nonneg_left curv (show 0≤2*(L- -L) by linarith)
    have A : (C/θ/(L- -L))=C*θ/2 := by dsimp [L]; field_simp; ring
    rw [A] at H
    have e : 2*(L- -L)*(C^2*θ^30)=4*C^2*θ^28 := by dsimp [L]; field_simp; ring
    rw [e] at c
    have p : θ^28≤θ^2 := pow_le_pow_of_le_one tp.le t1 (by decide)
    have K : (deriv f x)^2≤(3*C*θ)^2 := by
      nlinarith only [H,c,mul_le_mul_of_nonneg_left p (sq_nonneg C),sq_nonneg (C*θ)]
    exact (sq_le_sq.mp K).trans_eq (abs_of_nonneg (by positivity))
  have small (x : ℝ) (hx : |x|≤L) : |f x-f 0|≤3*C*θ*|x| := by
    simpa only [Real.norm_eq_abs,sub_zero] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => cf.differentiable (by decide) z)
      (fun z hz => (by simpa only [Real.norm_eq_abs] using fsmall z hz : ‖deriv f z‖≤_))
      (convex_Icc (-L) L) (show (0:ℝ)∈Icc (-L) L from ⟨neg_nonpos.mpr lp.le,lp.le⟩) (abs_le.mp hx)
  let v := fun x => if |x|≤L ∨ w x≠0 then f x else 0
  have v0 : v 0=f 0 := ite_eq_left (.inl (by simpa using lp.le))
  have vm (x : ℝ) : v x*w x=f x*w x := by
    by_cases h : w x=0
    · simp [h]
    · rw [show v x=f x from ite_eq_left (.inr h)]
  have vh (x : ℝ) : |v x|≤C/θ := by
    by_cases h : |x|≤L ∨ w x≠0
    · rw [show v x=f x from ite_eq_left h]; exact height x h
    · rw [show v x=0 from ite_eq_right h,abs_zero]; positivity
  have fi : Integrable (fun x => v x*w x) :=
    (iw.abs.const_mul (C/θ)).mono
      (by simp_rw [vm]; exact cf.continuous.aestronglyMeasurable.mul iw.aestronglyMeasurable)
      (Eventually.of_forall (fun x => by
        simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (div_nonneg cp tp.le)]
        exact mul_le_mul_of_nonneg_right (vh x) (abs_nonneg _)))
  have large (x : ℝ) (_ : L < |x|) : |v x-v 0|≤2*(C/θ) := by
    linarith only [abs_sub (v x) (v 0),vh x,vh 0]
  have z := reverse_joint_actual_phase_value v w (div_nonneg cp tp.le)
    (show 0≤3*C*θ by positivity) iw fi mw (by simpa only [vm] using orth) den large
    (fun x hx => by rw [show v x=f x from ite_eq_left (.inl hx),v0]; exact small x hx)
  rw [v0] at z
  have cost := mul_le_mul_of_nonneg_left tail (show 0≤2*(C/θ) by positivity)
  have e : 2*(C/θ)*(T*θ^2)=2*C*T*θ := by field_simp
  rw [e] at cost
  intro x hx
  refine ⟨fsmall x hx,?_⟩
  have tri := abs_add_le (f x-f 0) (f 0)
  rw [sub_add_cancel] at tri
  dsimp only [P]
  nlinarith only [tri,small x (abs_le.mpr hx),z,cost]
end KS.Stability
