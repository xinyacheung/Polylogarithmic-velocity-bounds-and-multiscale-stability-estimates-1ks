import KS.Stability.SeparatedScales.ReceiverLongWingSamples
import KS.Stability.SeparatedScales.ReceiverLongWingPowers
import KS.Stability.SeparatedScales.ReceiverLongAffine
import KS.Stability.Reverse.JointActualNormalizedCurvature
import KS.Stability.Reverse.JointNormalizedShapeJetIdentity
import KS.Stability.FiniteIntervals.HLReceiverPointData
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Derive the actual micro calibration from the coarse measured jump,
a single physical curvature clock on the larger plateau, and the value
of its fitted phase. Endpoint oscillations are bounded by the parent
alone, so no registered velocity midpoint bound is assumed. -/
theorem separated_scale_receiver_long_true_wings
    {g b d s q A Z : ℝ} (g0 : 0≤g) (qp : 0<q) (tail : g/3<d) (wide : d<b)
    (room : b<(1-g)/3) (s1 : g-b≤ -(d+q)) (s2 : b-30*s≤ -2*(d+q))
    (ap : 0≤A) (zp : 0≤Z) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ M : ℝ in atTop,let R:=M^(-1/3+d)
    let L:=M^b
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {D α : ℝ} (p : HLProtectedReceiver φ hφ M D α),0≤D →
    ∀ {t X ξ m k pre post : ℝ}, t∈Icc p.start p.finish → |X-p.center t|≤3*p.width →
    |ξ-X|≤M^D*M → 0<k → M^(1-g)/16≤k^3 → k^3≤M → ∀ rp : 0<R,
    ∀ Φ ψ : ℝ→ℝ,ContDiff ℝ 2 Φ → ContDiff ℝ 2 ψ → (∀ z,|Φ z|≤Z) →
    (∀ z,0≤z → |Φ z+1|≤6*Real.exp (-(1/3:ℝ)*z) ∧ |Φ (-z)-1|≤6*Real.exp (-(1/3:ℝ)*z)) →
    let U:=physicalKSHeightSlope φ hφ t
    let V:=fun x=>U x-m-k^3*Φ (k*(x-ξ))
    |(U ξ-m)/k^3-Φ 0|≤A*M^(-q) →
    pre≤ξ-L/k → ξ+L/k≤post → (∀ x∈Ioo (ξ-L/k) (ξ+L/k),ψ x=1) →
    (∫ x in pre..post,(deriv (deriv (ψ*V)) x)^2)≤(k^3)^3*M^(-30*s) →
    let E:=k^3*(B*M^(-q))
    |physicalTwoFlankCenter φ hφ R rp t ξ-m|≤E ∧ |physicalTwoFlankHalfJump φ hφ R rp t ξ-k^3|≤E := by
  let C:=32+2*Z
  let B:=A+2*(3*C+2)+6
  have cp : 0≤C:=by dsimp only [C];positivity
  have bp : 0≤B:=by dsimp only [B];positivity
  refine ⟨B,bp,?_⟩
  filter_upwards [separated_scale_receiver_long_wing_powers qp tail wide room] with M powers
  intro R L φ hφ D α p d0 t X ξ m k pre post ht hx near kp macroAmp bound rp Φ ψ cΦ cψ cap far U V center pl pu flat cost
  obtain ⟨hm,span,sc⟩:=powers
  obtain ⟨size,kR,decay,ratio⟩:=sc k kp macroAmp bound
  have vp:=zero_lt_one.trans_le hm
  have lp : 0<L:=Real.rpow_pos_of_pos vp _
  have kp3:=pow_pos kp 3
  have buffer:=one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hm d0) hm
  have w0 : 0≤p.width:=by linarith only [hx,abs_nonneg (X-p.center t)]
  have past (y : ℝ) (hy : |y-ξ|≤1):=p.foot t ht y (by
    linarith only [abs_sub_le y ξ (p.center t),abs_sub_le ξ X (p.center t),near,hx,hy,buffer,w0])
  have tp : 0<t:=(past ξ (by norm_num)).2.1.trans_le (sub_le_self _ (by positivity))
  let pL:=ξ+k⁻¹*(-L)
  let pR:=ξ+k⁻¹*L
  have phase (z : ℝ) (h : |z|≤L) : |ξ+k⁻¹*z-ξ|≤1:=by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (inv_pos.mpr kp)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr kp.le)).trans (by simpa only [div_eq_inv_mul] using size)
  have raw (z : ℝ) (hz : |z|≤L) : |U (ξ+k⁻¹*z)-p.layer.speed|≤M:=by
    have H:=(past _ (phase z hz)).2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    simpa only [mul_zero,add_zero] using H
  have ur : |U pR-p.layer.speed|≤M:=raw L (by rw [abs_of_pos lp])
  have ul : |U pL-p.layer.speed|≤M:=raw (-L) (by rw [abs_neg,abs_of_pos lp])
  have ud : |U pR-U pL|≤2*M:=by
    have h:=abs_sub_le (U pR) p.layer.speed (U pL)
    rw [abs_sub_comm p.layer.speed (U pL)] at h;linarith only [h,ul,ur]
  have fd : |Φ L-Φ (-L)|≤2*Z:=by linarith only [abs_sub (Φ L) (Φ (-L)),cap L,cap (-L)]
  let f:=fun y=>(U (ξ+k⁻¹*y)-m)/k^3-Φ y
  have cg:=(reverse_joint_normalized_shape_jet_identity (φ:=φ) (hφ:=hφ) (k:=k) (ξ:=ξ) (m:=m) tp kp 2 (by decide) Φ cΦ).1
  have G1 : 1≤M^g:=Real.one_le_rpow hm g0
  have osc : |f L-f (-L)|≤C*M^g:=by
    have eq : f L-f (-L)=(U pR-U pL)/k^3-(Φ L-Φ (-L)):=by dsimp only [f,pR,pL];ring
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos kp3]
    have ud':=div_le_div_of_nonneg_right ud kp3.le
    rw [mul_div_assoc] at ud'
    have zcap:=mul_le_mul_of_nonneg_left G1 zp
    dsimp only [C];nlinarith only [ud',ratio,zcap,fd]
  have id:=reverse_joint_actual_normalized_curvature (φ:=φ) (hφ:=hφ) t k ξ m L kp lp.le Φ ψ flat
  change k^9*(∫ y in (-L)..L,(deriv (deriv f) y)^2)=∫ x in (ξ-L/k)..(ξ+L/k),(deriv (deriv (ψ*V)) x)^2 at id
  have Uc : ContDiff ℝ 2 U:=(physicalKSHeightSlope_space_contDiff_four φ hφ tp).of_le (by norm_num)
  have Vc : ContDiff ℝ 2 V:=(Uc.sub contDiff_const).sub (contDiff_const.mul (cΦ.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have cont : Continuous (deriv (deriv (ψ*V))):=(show ContDiff ℝ 0 _ from (cψ.mul Vc).deriv'.deriv').continuous
  have span' : ξ-L/k≤ξ+L/k:=by linarith only [div_nonneg lp.le kp.le]
  have loc:=intervalIntegral.integral_mono_interval (μ:=volume) pl span' pu (.of_forall fun _=>sq_nonneg _) ((cont.pow 2).intervalIntegrable pre post)
  have fee : (∫ y in (-L)..L,(deriv (deriv f) y)^2)≤M^(-30*s):=by
    apply (mul_le_mul_iff_right₀ (pow_pos kp 9)).mp
    rw [id,show k^9=(k^3)^3 by ring];exact loc.trans cost
  have anchored : |f 0|≤A*M^(-q):=by simpa only [f,mul_zero,add_zero] using center
  have vals:=separated_scale_receiver_long_affine_values hm cp s1 s2 span f cg osc fee anchored
  exact separated_scale_receiver_long_wing_samples vp tp kp rp kR decay Φ far vals

end KS.Stability


