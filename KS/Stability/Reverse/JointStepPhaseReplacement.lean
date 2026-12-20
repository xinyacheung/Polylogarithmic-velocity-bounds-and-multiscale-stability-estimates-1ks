import KS.Stability.Reverse.JointStepPhaseEnergy
open Set Filter MeasureTheory
namespace KS.Stability

/-- Uniform replacement of the true wave by its step at the same physical
phase. All velocity bounds are restricted to the actual sampling support;
the full-profile error contributes its L¹ mass at scale 1/k. -/
theorem reverse_joint_step_phase_replacement (U Φ χ : ℝ→ℝ)
    (cU : Continuous U) (cf : Continuous Φ) (cw : Continuous χ)
    (ck : HasCompactSupport χ) (range : ∀ x,χ x∈Icc (0:ℝ) 1) {M Z m a k : ℝ}
    (mp : 0≤M) (zp : 0≤Z) (ap : 0≤a) (kp : 0<k)
    (cap : ∀ x,χ x≠0 → |U x-m|≤M) (wave : ∀ y,|Φ y|≤Z) :
    let S := fun y : ℝ => if y≤0 then (1:ℝ) else -1
    let d := fun y => |Φ y-S y|
    let Q := fun Y => ∫ x,χ x*(U x-m-a*Φ (k*(x-Y)))^2
    let P := fun Y => ∫ x,χ x*(U x-(if x≤Y then m+a else m-a))^2
    Integrable d → ∀ Y, |Q Y-P Y|≤a*(2*M+a*(Z+1))*k⁻¹*(∫ y,d y) := by
  intro S d Q P id Y
  let loc := fun x => k*(x-Y)
  let F := fun x => χ x*(U x-m-a*Φ (loc x))^2
  let G := fun x => χ x*(U x-(if x≤Y then m+a else m-a))^2
  let C := a*(2*M+a*(Z+1))
  have lc : Continuous loc := continuous_const.mul (continuous_id.sub continuous_const)
  have fc : Continuous F := cw.mul (((cU.sub continuous_const).sub (continuous_const.mul (cf.comp lc))).pow 2)
  have fk : HasCompactSupport F := ck.mul_right (f':=fun x => (U x-m-a*Φ (loc x))^2)
  have fI : Integrable F := fc.integrable_of_hasCompactSupport fk
  have GI (q : ℝ) : Integrable (fun x => χ x*(U x-q)^2) := by
    have hc : Continuous (fun x => χ x*(U x-q)^2) := cw.mul ((cU.sub continuous_const).pow 2)
    have hk : HasCompactSupport (fun x => χ x*(U x-q)^2) := ck.mul_right (f':=fun x => (U x-q)^2)
    exact hc.integrable_of_hasCompactSupport hk
  have gI : Integrable G := by
    have H := Integrable.piecewise (measurableSet_Iic (a:=Y)).nullMeasurableSet (GI (m+a)).integrableOn (GI (m-a)).integrableOn
    exact H.congr (Eventually.of_forall (fun x => by by_cases h : x≤Y <;> simp [G,Set.piecewise,h]))
  have dI : Integrable (fun x => d (loc x)) :=
    ((integrable_comp_mul_left_iff d kp.ne').mpr id).comp_sub_right Y
  have sm (x : ℝ) : (if x≤Y then m+a else m-a)=m+a*S (loc x) := by
    have e : loc x≤0 ↔ x≤Y := by
      change k*(x-Y)≤0 ↔ x≤Y
      constructor
      · intro h
        by_contra! h'
        exact (not_lt_of_ge h) (mul_pos kp (sub_pos.mpr h'))
      · intro h
        exact mul_nonpos_of_nonneg_of_nonpos kp.le (sub_nonpos.mpr h)
    by_cases h : x≤Y <;> simp [h,S,e]; ring
  have sz (x : ℝ) : |S (loc x)|=1 := by dsimp [S]; split <;> norm_num
  have bound (x : ℝ) : |F x-G x|≤C*d (loc x) := by
    by_cases h : χ x=0
    · simp [F,G,h,C,d]; positivity
    have diff : F x-G x=χ x*(a*(S (loc x)-Φ (loc x)))*(2*(U x-m)-a*(Φ (loc x)+S (loc x))) := by
      dsimp only [F,G]; rw [sm]; ring
    rw [diff,abs_mul,abs_mul,abs_mul,abs_of_nonneg (range x).1,abs_of_nonneg ap,
      abs_sub_comm (S (loc x)) (Φ (loc x))]
    have b : |2*(U x-m)-a*(Φ (loc x)+S (loc x))|≤2*M+a*(Z+1) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ap,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
      · exact cap x h
      · exact (abs_add_le _ _).trans (add_le_add (wave _) (le_of_eq (sz x)))
    have prod := mul_le_mul ((mul_le_mul_of_nonneg_right (range x).2
      (mul_nonneg ap (abs_nonneg (Φ (loc x)-S (loc x)))))) b (abs_nonneg _) (by positivity)
    dsimp only [C,d]; nlinarith only [prod]
  change |(∫ x,F x)-∫ x,G x|≤_
  rw [←integral_sub fI gI]
  refine (abs_integral_le_integral_abs (f:=fun x => F x-G x)).trans
    ((integral_mono (fI.sub gI).abs (dI.const_mul C) bound).trans_eq ?_)
  rw [integral_const_mul]
  change C*(∫ x,(fun z => d (k*z)) (x-Y))=_
  rw [integral_sub_right_eq_self (fun z : ℝ => d (k*z)) Y (μ:=volume),Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr kp),smul_eq_mul]
  dsimp only [C]; ring
end KS.Stability
