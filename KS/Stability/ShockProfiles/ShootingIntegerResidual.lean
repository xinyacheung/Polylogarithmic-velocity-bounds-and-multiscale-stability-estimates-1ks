import KS.Stability.ShockProfiles.ShootingIntegerBox
open Complex
namespace KS.Stability.ShotIntBox
/-- The box for a proposed quotient is verified by multiplication by
the actual complex denominator. All finite decisions use integers. -/
def residualOK (num den out : ShotIntBox) : Bool :=
  let err := (num.add (den.mul out.point).neg).upper
  decide (0<den.lower ∧ shotScale*err≤den.lower*out.re.rad ∧ shotScale*err≤den.lower*out.im.rad)
theorem holds_residual {num den out : ShotIntBox} {a b : ℂ}
    (hn : num.Holds a) (hd : den.Holds b) (ok : residualOK num den out=true) :
    out.Holds (a/b) := by
  let P : ℝ := shotScale
  let E := (num.add (den.mul out.point).neg).upper
  let D := den.lower
  have K : 0<D ∧ shotScale*E≤D*out.re.rad ∧ shotScale*E≤D*out.im.rad :=
    of_decide_eq_true ok
  have dp : (0:ℝ)<D := by exact_mod_cast K.1
  have pp : 0<P := by norm_num [P,shotScale]
  have low : (D:ℝ)≤P*‖b‖ := (norm_bounds hd).1
  have np : 0<‖b‖ := by by_contra! h;nlinarith only [low,dp,mul_nonpos_of_nonneg_of_nonpos pp.le h]
  have nz : b≠0 := norm_pos_iff.mp np
  have err : P*‖a-b*out.center‖≤(E:ℝ) := by
    simpa only [sub_eq_add_neg] using (norm_bounds (holds_add hn (holds_neg (holds_mul hd (holds_point out))))).2
  have id : (a/b-out.center)*b=a-b*out.center := by field_simp [nz]
  rw [←id,norm_mul] at err
  have step : (P*‖a/b-out.center‖)*(D:ℝ)≤P*(E:ℝ) := by
    have H:=mul_le_mul_of_nonneg_left low (mul_nonneg pp.le (norm_nonneg (a/b-out.center)))
    nlinarith only [H,mul_le_mul_of_nonneg_left err pp.le]
  have bound (r : ℤ) (hr : shotScale*E≤D*r) : P*‖a/b-out.center‖≤r := by
    have h : P*(E:ℝ)≤(D:ℝ)*r := by dsimp [P];exact_mod_cast hr
    apply (mul_le_mul_iff_left₀ dp).mp
    linarith only [step,h,show (D:ℝ)*r=(r:ℝ)*D by ring]
  have re:= (mul_le_mul_of_nonneg_left (abs_re_le_norm (a/b-out.center)) pp.le).trans (bound _ K.2.1)
  have im:= (mul_le_mul_of_nonneg_left (abs_im_le_norm (a/b-out.center)) pp.le).trans (bound _ K.2.2)
  have scale (x : ℝ) (m : ℤ) : P*|x-(m:ℝ)/P|=|P*x-m| := by
    rw [←abs_of_pos pp,←abs_mul,abs_of_pos pp]
    congr 1;field_simp [pp.ne']
  change P*|(a/b).re-(out.re.mid:ℝ)/P|≤_ at re
  change P*|(a/b).im-(out.im.mid:ℝ)/P|≤_ at im
  rw [scale] at re im
  exact ⟨re,im⟩

end KS.Stability.ShotIntBox
