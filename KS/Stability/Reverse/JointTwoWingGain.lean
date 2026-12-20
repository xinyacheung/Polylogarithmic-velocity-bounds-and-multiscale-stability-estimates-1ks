import KS.Stability.Reverse.JointFiniteWingSaturation
open Set MeasureTheory
namespace KS.Stability

/-- The two genuine sides bind to one oriented integral at the same
central label, through the actual compact support. -/
theorem reverse_joint_two_wing_gain (F χ : ℝ→ℝ) (cf : Continuous F)
    (cw : Continuous χ) {z c W R g M P : ℝ} (cp : 0≤c) (cW : c≤W) (WR : W≤R)
    (gp : 0≤g) (mp : 0≤M) (pp : 0≤P) (nn : ∀ x,0≤χ x)
    (flat : ∀ x, |x-z|≤W → χ x=1) (core : ∀ x, |x-z|≤c → |F x|≤M)
    (off : ∀ x,R < |x-z| → χ x=0 ∧ F x=0)
    (right : ∀ y∈Icc c R,g*(∫ x in (z+c)..(z+y),χ x)-P≤∫ x in (z+c)..(z+y),F x)
    (left : ∀ y∈Icc c R,g*(∫ x in (z-y)..(z-c),χ x)-P≤ -(∫ x in (z-y)..(z-c),F x)) :
    ∀ Y,g*min |Y-z| W-((M+g)*c+P)≤∫ x in z..Y,F x := by
  let ev := fun (x : ℝ) => z+x
  let od := fun (x : ℝ) => z-x
  have eadd (f : ℝ→ℝ) (a b : ℝ) : (∫ x in a..b,f (ev x))=∫ x in (z+a)..(z+b),f x :=
    intervalIntegral.integral_comp_add_left (f:=f) z
  have esub (f : ℝ→ℝ) (a b : ℝ) : (∫ x in a..b,f (od x))=∫ x in (z-b)..(z-a),f x :=
    intervalIntegral.integral_comp_sub_left (f:=f) z
  have ep (x : ℝ) (hx : 0≤x) : |ev x-z|=x := by simp [ev,abs_of_nonneg hx]
  have en (x : ℝ) (hx : 0≤x) : |od x-z|=x := by rw [show od x-z= -x by dsimp [od]; ring,abs_neg,abs_of_nonneg hx]
  have R0 := cp.trans (cW.trans WR)
  have pr := reverse_joint_finite_wing_saturation (fun x => F (ev x)) (fun x => χ (ev x))
    (cf.comp (continuous_const.add continuous_id)) (cw.comp (continuous_const.add continuous_id))
    cp cW WR gp mp pp (fun x => nn _) (fun x hx => flat _ ((ep x hx.1).trans_le hx.2))
    (fun x hx => (abs_le.mp (core _ ((ep x hx.1).trans_le hx.2))).1)
    (fun x hx => off _ (hx.trans_eq (ep x (R0.trans hx.le)).symm))
    (fun x hx => by rw [eadd,eadd]; exact right x hx)
  have pl := reverse_joint_finite_wing_saturation (fun x => -(F (od x))) (fun x => χ (od x))
    (cf.comp (continuous_const.sub continuous_id)).neg (cw.comp (continuous_const.sub continuous_id))
    cp cW WR gp mp pp (fun x => nn _) (fun x hx => flat _ ((en x hx.1).trans_le hx.2))
    (fun x hx => neg_le_neg ((abs_le.mp (core _ ((en x hx.1).trans_le hx.2))).2))
    (fun x hx => by obtain ⟨a,b⟩ := off _ (hx.trans_eq (en x (R0.trans hx.le)).symm); exact ⟨a,by rw [b,neg_zero]⟩)
    (fun x hx => by rw [esub,intervalIntegral.integral_neg,esub]; exact left x hx)
  intro Y
  rcases le_total z Y with zy|yz
  · have H := pr (Y-z) (sub_nonneg.mpr zy)
    rwa [eadd,add_zero,add_sub_cancel,←abs_of_nonneg (sub_nonneg.mpr zy)] at H
  · have H := pl (z-Y) (sub_nonneg.mpr yz)
    rw [intervalIntegral.integral_neg,esub,sub_sub_cancel,sub_zero,intervalIntegral.integral_symm] at H
    simpa only [neg_neg,abs_of_nonpos (sub_nonpos.mpr yz),neg_sub] using H
end KS.Stability
