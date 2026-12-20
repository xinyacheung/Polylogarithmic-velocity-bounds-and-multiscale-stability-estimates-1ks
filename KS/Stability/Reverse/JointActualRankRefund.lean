import KS.Stability.Reverse.JointAllPhaseRankRefund
open Set Filter MeasureTheory
namespace KS.Stability

/-- The physical rank fee at a true finite-phase minimizer is bounded by
a single sampling-width loss, using the same physical discrepancy and
the restoring potential of the same wave. -/
theorem reverse_joint_actual_rank_refund {φ : H1} {hφ} {t k ξ m A L Z : ℝ}
    (ht : 0<t) (kp : 0<k) (ap : 0≤A) (lp : 0<L) (zp : 0≤Z)
    (Φ ψ : ℝ→ℝ) (cf : ContDiff ℝ 1 Φ) (cw : Continuous ψ)
    (ck : HasCompactSupport ψ) (pp : ∀ x,0≤ψ x)
    (cap : ∀ y,|Φ y|≤Z ∧ |deriv Φ y|≤Z)
    (i0 : Integrable (fun x => |deriv Φ x|)) (i1 : Integrable (fun x => |x| *|deriv Φ x|))
    (i2 : Integrable (fun x => |x|^2*|deriv Φ x|)) :
    let U := physicalKSHeightSlope φ hφ t
    let S := fun Y x => m+k^3*Φ (k*(x-Y))
    let P := fun Y => ∫ x,ψ x^2*(U x-S Y x)^2
    let w := fun y => ψ (ξ+k⁻¹*y)
    let M := (∫ x,|deriv Φ x|)+(∫ x,|x| *|deriv Φ x|)+(∫ x,|x|^2*|deriv Φ x|)
    let R := ∫ x,ψ x*(U x-S ξ x)*deriv (S ξ) x
    (∀ Y,P ξ≤P Y) → (∀ y, |w y-w 0|≤L*|y|) →
    (∀ x,ψ x≠0 → |U x-S ξ x|≤A) →
    |R|≤k^3*(A*L*M) ∧ R^2/(4*k^3)≤k^3/4*(A*L*M)^2 := by
  intro U S P w M R min lip height
  let loc := fun y => ξ+k⁻¹*y
  let v := fun y => U (loc y)-S ξ (loc y)
  let χ := fun x => ψ x^2
  have K : HasCompactSupport χ := by simpa only [χ,pow_two,Pi.mul_def] using ck.mul_right (f':=ψ)
  have lc : Continuous loc := continuous_const.add (continuous_const.mul continuous_id)
  have cU : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have cv : Continuous v := (cU.comp lc).sub (continuous_const.add
    (continuous_const.mul (cf.continuous.comp (continuous_const.mul (lc.sub continuous_const)))))
  have kw : HasCompactSupport w :=
    (ck.comp_homeomorph (Homeomorph.addLeft ξ)).comp_homeomorph
      (Homeomorph.mulLeft₀ k⁻¹ (inv_ne_zero kp.ne'))
  have arg (y : ℝ) : k*(loc y-ξ)=y := by dsimp [loc]; field_simp; ring
  have low := reverse_joint_actual_normalized_phase (φ:=φ) (hφ:=hφ) (ξ:=ξ) (m:=m)
    ht kp Φ χ cf (cw.pow 2) K zp cap (fun Y => by simpa only [P,S,χ,sub_add_eq_sub_sub] using min Y)
  have orth : (∫ y,w y^2*v y*deriv Φ y)=0 := by
    have e (y : ℝ) : w y^2*v y*deriv Φ y=
        k^3*(((U (loc y)-m)/k^3-Φ y)*(χ (loc y)*deriv Φ y)) := by
      change (ψ (loc y))^2*(U (loc y)-(m+k^3*Φ (k*(loc y-ξ))))*deriv Φ y = k^3*(((U (loc y)-m)/k^3-Φ y)*((ψ (loc y))^2*deriv Φ y))
      rw [arg]; field_simp; ring
    simp_rw [e]; rw [integral_const_mul,low,mul_zero]
  have h := reverse_joint_all_phase_rank_refund v w (deriv Φ) cv (cw.comp lc) kw
    (show Continuous (deriv Φ) from (show ContDiff ℝ 0 (deriv Φ) from cf.deriv').continuous)
    ap lp (fun _ => pp _) lip (fun _ nz => height _ nz) i0 i1 i2 orth
  have dS (x : ℝ) : deriv (S ξ) x=k^4*deriv Φ (k*(x-ξ)) := by
    have d : HasDerivAt (fun y : ℝ => k*(y-ξ)) k x := by simpa using ((hasDerivAt_id x).sub_const ξ).const_mul k
    have h := ((((cf.differentiable (by decide) _).hasDerivAt.comp x d).const_mul (k^3)).const_add m).deriv
    exact h.trans (by ring)
  let G := fun x => ψ x*(U x-S ξ x)*deriv (S ξ) x
  have ch : (∫ y,G (loc y))=k*R := by
    change (∫ y,(fun x => G (ξ+x)) (k⁻¹*y))=_
    rw [Measure.integral_comp_inv_mul_left (fun x => G (ξ+x)) k,abs_of_pos kp,integral_add_left_eq_self,smul_eq_mul]
  have e (y : ℝ) : G (loc y)=k^4*(w y*v y*deriv Φ y) := by dsimp only [G]; rw [dS,arg]; dsimp only [w,v,loc]; ring
  simp_rw [e] at ch
  rw [integral_const_mul] at ch
  have same : R=k^3*(∫ y,w y*v y*deriv Φ y) := by apply mul_left_cancel₀ kp.ne'; nlinarith only [ch]
  have b : |R|≤k^3*(A*L*M) := by
    rw [same,abs_mul,abs_of_pos (pow_pos kp 3)]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg kp.le _)
  refine ⟨b,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have sq := pow_le_pow_left₀ (abs_nonneg R) b 2
  rw [sq_abs] at sq
  nlinarith only [sq]
end KS.Stability
