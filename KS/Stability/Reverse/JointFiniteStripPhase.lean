import KS.Stability.Reverse.JointActualIsolatedPhase
import KS.Stability.Reverse.JointLocalWingGain
open Set Filter MeasureTheory
namespace KS.Stability
/-- The actual phase uses only the signed discrepancy on the two protected strips. -/
theorem reverse_joint_finite_strip_phase (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (P Δ : ℝ→ℝ) {t a k m z c W R g M D Z : ℝ}
    (ht : 0<t) (ap : 0<a) (kp : 0<k) (cp : 0≤c) (cW : c≤W)
    (wp : 0<W) (WR : W≤R) (gp : 0<g) (mp : 0≤M) (dp : 0≤D) (zp : 0≤Z)
    (Φ χ : ℝ→ℝ) (cf : Continuous Φ) (cw : ContDiff ℝ 1 χ)
    (ck : HasCompactSupport χ) (range : ∀ x,χ x∈Icc (0:ℝ) 1)
    (flat : ∀ x,|x-z|≤W → χ x=1) (off : ∀ x,R < |x-z| → χ x=0)
    (wave : ∀ y,|Φ y|≤Z) :
    let U := physicalKSHeightSlope φ hφ t
    let Q := fun Y => ∫ x,χ x*(U x-m-a*Φ (k*(x-Y)))^2
    let C := a*(2*M+a*(Z+1))*k⁻¹*(∫ y,|Φ y-(if y≤0 then 1 else -1)|)
    let T := 2+∫ x,|deriv χ x|
    let E := (M+g)*c+D*T
    Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) →
    (∀ x,χ x≠0 → |U x-m|≤M) →
    ContinuousOn P (Icc (z-R) (z+R)) → (∀ x,c≤|x-z| → |x-z|≤R → HasDerivAt Δ (U x-P x) x) → (∀ x,c≤|x-z| → |x-z|≤R → |Δ x|≤D) →
    (∀ x∈Icc (z+c) (z+R),χ x≠0 → g≤m-P x) →
    (∀ x∈Icc (z-R) (z-c),χ x≠0 → g≤P x-m) →
    2*C<4*a*(g*W-E) →
    (∃ ξ,∀ y,Q ξ≤Q y) ∧ ∀ ξ,Q ξ≤Q z → |ξ-z|<W ∧ 4*a*g*|ξ-z|≤4*a*E+2*C := by
  intro U Q C T E dint cap pc du depth right left high
  have cu := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have cq : Continuous Q := by
    let F := fun Y x => χ x*(U x-m-a*Φ (k*(x-Y)))^2
    have cs : Continuous (Function.uncurry F) :=
      (cw.continuous.comp continuous_snd).mul (((cu.comp continuous_snd).sub continuous_const).sub
        (continuous_const.mul (cf.comp (continuous_const.mul (continuous_snd.sub continuous_fst)))) |>.pow 2)
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support (f:=F) (μ:=volume) ck cs.continuousOn
      (fun Y x _ hx => by dsimp [F]; rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])
  have repl := reverse_joint_step_phase_replacement U Φ χ cu cf cw.continuous ck range mp zp ap.le kp cap wave dint
  apply reverse_joint_quantitative_phase_location U χ Q cu cw.continuous ck cq ap wp gp high repl
  let F := fun x => χ x*(m-U x)
  have fcont : Continuous F := cw.continuous.mul (continuous_const.sub cu)
  have dc : Continuous (deriv χ) := (show ContDiff ℝ 0 (deriv χ) from cw.deriv').continuous
  have di : Integrable (fun x => |deriv χ x|) := dc.abs.integrable_of_hasCompactSupport ck.deriv.abs
  have paid (l r : ℝ) (lr : l≤r) :
      D*(|χ l|+|χ r|+∫ x in l..r,|deriv χ x|)≤D*T := by
    apply mul_le_mul_of_nonneg_left _ dp
    rw [abs_of_nonneg (range l).1,abs_of_nonneg (range r).1,intervalIntegral.integral_of_le lr]
    have K := setIntegral_le_integral (s:=Ioc l r) di (Eventually.of_forall (fun x => abs_nonneg (deriv χ x)))
    dsimp only [T]; linarith only [(range l).2,(range r).2,K]
  apply reverse_joint_two_wing_gain F χ fcont cw.continuous cp cW WR gp.le mp
    (mul_nonneg dp (by dsimp only [T]; positivity)) (fun x => (range x).1) flat
  · intro x hx
    by_cases zero : χ x=0
    · simp [F,zero,mp]
    · change |χ x*(m-U x)|≤M
      rw [abs_mul,abs_of_nonneg (range x).1,abs_sub_comm m]
      exact (mul_le_mul (range x).2 (cap x zero) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  · intro x hx
    exact ⟨off x hx,by dsimp only [F]; rw [off x hx,zero_mul]⟩
  · intro y hy
    have ab : z+c≤z+y := by linarith only [hy.1]
    have H := reverse_joint_local_wing_gain U P Δ ab (m:=m) (A:=g) (sign:=1) (by norm_num) χ cw
      (fun x _ => (range x).1)
      cu.continuousOn (pc.mono (Icc_subset_Icc (by linarith only [cp,cW,WR]) (by linarith only [hy.2])))
      (fun x hx => du x (by rw [abs_of_nonneg (by linarith only [cp,hx.1] : 0≤x-z)]; linarith only [hx.1])
        (by rw [abs_of_nonneg (by linarith only [cp,hx.1] : 0≤x-z)]; linarith only [hx.2,hy.2]))
      (fun x hx => depth x (by rw [abs_of_nonneg (by linarith only [cp,hx.1] : 0≤x-z)]; linarith only [hx.1])
        (by rw [abs_of_nonneg (by linarith only [cp,hx.1] : 0≤x-z)]; linarith only [hx.2,hy.2]))
      (fun x hx nz => by rw [one_mul]; exact right x ⟨hx.1,by linarith only [hx.2,hy.2]⟩ nz)
    rw [one_mul] at H
    exact (sub_le_sub_left (paid _ _ ab) _).trans H
  · intro y hy
    have ab : z-y≤z-c := by linarith only [hy.1]
    have H := reverse_joint_local_wing_gain U P Δ ab (m:=m) (A:=g) (sign:= -1) (by norm_num) χ cw
      (fun x _ => (range x).1)
      cu.continuousOn (pc.mono (Icc_subset_Icc (by linarith only [hy.2]) (by linarith only [cp,cW,WR])))
      (fun x hx => du x (by rw [abs_of_nonpos (by linarith only [cp,hx.2] : x-z≤0)]; linarith only [hx.2])
        (by rw [abs_of_nonpos (by linarith only [cp,hx.2] : x-z≤0)]; linarith only [hx.1,hy.2]))
      (fun x hx => depth x (by rw [abs_of_nonpos (by linarith only [cp,hx.2] : x-z≤0)]; linarith only [hx.2])
        (by rw [abs_of_nonpos (by linarith only [cp,hx.2] : x-z≤0)]; linarith only [hx.1,hy.2]))
      (fun x hx nz => by have h := left x ⟨by linarith only [hx.1,hy.2],hx.2⟩ nz; linarith only [h])
    rw [neg_one_mul] at H
    exact (sub_le_sub_left (paid _ _ ab) _).trans H
end KS.Stability

