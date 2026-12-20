import Mathlib.Analysis.Calculus.Deriv.Inv
import KS.Stability.Reverse.JointLocalMarkerBarrier
import KS.Stability.Reverse.JointLocalSqrtBarrier
open Set Filter MeasureTheory
namespace KS.Stability

/-- Sharp-in-time local tube for a signed moving marker/free-ray separation.
The rate is required only while a full one-sided probing segment fits
between the actual paths. -/
theorem reverse_joint_local_ray_tube (D : ℝ → ℝ) {h r T : ℝ}
    (hp : 0<h) (rp : 0≤r) (tp : 0≤T) (init : D 0≤0)
    (ac : AbsolutelyContinuousOnInterval D 0 T)
    (rate : ∀ᵐ t : ℝ, t∈Icc 0 T → 0<t → h*(r*Real.sqrt t)≤D t →
      deriv D t≤D t/(h+t)+(5/2:ℝ)*(r*Real.sqrt t)) :
    D T≤(h+8*T)*(r*Real.sqrt T) := by
  let B := fun z : ℝ => (h+8*z)*(r*Real.sqrt z)
  let W := fun z : ℝ => (D z-B z)/(h+z)
  have dn (z : ℝ) (hz : z∈Icc 0 T) : h+z≠0 := (add_pos_of_pos_of_nonneg hp hz.1).ne'
  have BC : Continuous B := by dsimp only [B]; fun_prop
  have C : ContinuousOn W (Icc 0 T) := by
    have DC := ac.continuousOn
    rw [uIcc_of_le tp] at DC
    exact (DC.sub BC.continuousOn).div (continuous_const.add continuous_id).continuousOn dn
  have W0 : W 0≤0 := by
    simpa [W,B] using div_nonpos_of_nonpos_of_nonneg init hp.le
  have WA (s : ℝ) (sp : 0<s) (st : s≤T) : AbsolutelyContinuousOnInterval W s T := by
    have sub : uIcc s T ⊆ uIcc 0 T := by rw [uIcc_of_le st,uIcc_of_le tp]; exact Icc_subset_Icc sp.le le_rfl
    have nz (z : ℝ) (hz : z∈uIcc s T) : z≠0 := by rw [uIcc_of_le st] at hz; exact (sp.trans_le hz.1).ne'
    have nz' (z : ℝ) (hz : z∈uIcc s T) : h+z≠0 := by apply dn; rw [←uIcc_of_le tp]; exact sub hz
    have bs : ContDiffOn ℝ 1 B (uIcc s T) := (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).mul
      (contDiffOn_const.mul (contDiffOn_id.sqrt nz))
    have inv : ContDiffOn ℝ 1 (fun z : ℝ => (h+z)⁻¹) (uIcc s T) := (contDiffOn_const.add contDiffOn_id).inv nz'
    simpa only [W,div_eq_mul_inv,Pi.sub_apply] using
      (((ac.mono sub).sub bs.absolutelyContinuousOnInterval).fun_mul inv.absolutelyContinuousOnInterval)
  have R : ∀ᵐ t : ℝ, t∈Icc 0 T → 0<W t → deriv W t≤0 := by
    filter_upwards [rate,ac.ae_differentiableAt,Measure.ae_ne volume (0:ℝ)] with t hr hd hn
    intro ht hw
    have tpos := lt_of_le_of_ne ht.1 (Ne.symm hn)
    have sum := add_pos hp tpos
    have large : B t<D t := sub_pos.mp ((div_pos_iff_of_pos_right sum).mp hw)
    have small : h*(r*Real.sqrt t)≤B t := by
      dsimp only [B]; nlinarith only [mul_nonneg tpos.le (mul_nonneg rp (Real.sqrt_nonneg t))]
    have RG := hr ht tpos (small.trans large.le)
    obtain ⟨hb,estimate⟩ := reverse_joint_local_sqrt_barrier hp rp tpos
    change B t/(h+t)+_≤_ at estimate
    have dz := ((hd (by rwa [uIcc_of_le tp])).hasDerivAt.sub hb).div ((hasDerivAt_id t).const_add h) sum.ne'
    change deriv (fun z => (D z-B z)/(h+z)) t ≤ 0
    have eqd := dz.deriv
    change deriv (fun z => (D z-B z)/(h+z)) t = ((deriv D t-_)*(h+t)-(D t-B t)*1)/(h+t)^2 at eqd
    rw [eqd]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have H := mul_le_mul_of_nonneg_right (sub_le_sub RG estimate) sum.le
    have e1 : D t/(h+t)*(h+t)=D t := div_mul_cancel₀ _ sum.ne'
    have e2 : B t/(h+t)*(h+t)=B t := div_mul_cancel₀ _ sum.ne'
    dsimp only [id] at *
    nlinarith only [H,e1,e2]
  have bound := reverse_joint_local_marker_barrier W tp C W0 WA R
  have raw := (div_le_iff₀ (add_pos_of_pos_of_nonneg hp tp)).mp bound
  simpa only [zero_mul,sub_nonpos] using raw

end KS.Stability


