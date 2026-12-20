import KS.Stability.Flanks.PhysicalShellTail
import KS.Stability.Flanks.WingBox
import KS.Stability.DeepWings.ActualTwoWingShellBudget
open Set MeasureTheory Filter SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- At an active marked time the transport shell of the actual
minimizer is bounded by the two full lab sample variances with a
uniform 1/rad slope and an explicit tail price. -/
theorem macro_flank_transport_box :
    ∃ Bχ : ℝ,0≤Bχ ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t rad z ξ k h V p speed l r Z : ℝ},0<t → ∀ rp : 0<rad,0<h → 0<V → 40*h*V≤rad →
    0<k → k^3≤V → |ξ-z|≤rad/2 → l≤r → |speed-p|≤V → 0≤Z →
    ∀ Φ : ℝ→ℝ,Continuous Φ → (∀ y,|Φ y|≤Z) →
    (∀ x,0≤x → |Φ x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |Φ (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x)) →
    let ψ:=macroFlankShapeCutoff rad z
    let χ:=fun x=>(ψ x)^2
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    let L:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel rad rp.ne') z) t
    let R:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-rad) (neg_ne_zero.mpr rp.ne')) z) t
    let m:=physicalTwoFlankCenter φ hφ rad rp t z
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>m+k^3*Φ (k*(x-ξ))
    physicalTwoFlankHalfJump φ hφ rad rp t z=k^3 → (∀ x,|x-z|≤2*rad → |U x-p|≤V) →
    (∫ x in l..r,deriv χ x*(U x-S x)^2*((S x-speed)/2+(U x-S x)/3))≤
      (Bχ*rad⁻¹)*(2*((2+Z)*V))*((∫ x,η (z-x)*(U x-L)^2)+(∫ x,η (x-z)*(U x-R)^2)+(36*V/(k*rad))^2*(12*rad)) := by
  obtain ⟨B,bp,shape⟩:=macro_flank_shape_cutoff
  refine ⟨2*B 1,by linarith only [bp 1],?_⟩
  intro φ hφ t rad z ξ k h V p speed l r Z tp rp hp vp large kp amp near lr sp zp Φ cf wave tail ψ χ η L R m U S jump bound
  obtain ⟨smooth,_,range,_,off,jets,_,_⟩:=shape rp hp vp large z
  have UC : Continuous U:=(physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have SC : Continuous S:=continuous_const.add (continuous_const.mul (cf.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have ηf:=deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*rad/5) (by positivity) (by positivity) (by linarith only [large,mul_pos hp vp])
  obtain ⟨mc,_,inner⟩:=macro_flank_physical_center_caps (φ:=φ) (hφ:=hφ) tp rp bound
  have Bp : 0≤(2+Z)*V:=by positivity
  have sl (x : ℝ) : deriv χ x=2*ψ x*deriv ψ x:=by
    have H:=((smooth.differentiable (by simp) x).hasDerivAt.pow 2).deriv
    simpa only [χ,ψ,Pi.pow_def,Nat.cast_ofNat,Nat.reduceSub,pow_one] using H
  have slope (x : ℝ) : |deriv χ x|≤2*B 1*rad⁻¹:=by
    have dx : |deriv ψ x|≤B 1*rad⁻¹:=by simpa only [iteratedDeriv_one,pow_one] using jets 1 x
    rw [sl,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (range x).1]
    nlinarith only [mul_le_mul_of_nonneg_right (range x).2 (abs_nonneg (deriv ψ x)),dx]
  have caps (x : ℝ) (nz : deriv χ x≠0) : |S x-speed|≤(2+Z)*V ∧ |U x-S x|≤(2+Z)*V:=by
    have inS : |x-z|≤2*rad:=le_of_not_gt (fun out=>nz (by rw [sl,show ψ x=0 from off x out.le];ring))
    have drift:=abs_sub_le m p speed
    rw [abs_sub_comm p speed] at drift
    have sc : |S x-m|≤V*Z:=by
      change |m+k^3*Φ (k*(x-ξ))-m|≤V*Z
      rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (pow_nonneg kp.le 3)]
      exact mul_le_mul amp (wave _) (abs_nonneg _) vp.le
    have hs:=abs_sub_le (S x) m speed
    have hu:=abs_sub_le (U x) m (S x)
    rw [abs_sub_comm m (S x)] at hu
    constructor <;> linarith only [sc,drift,hs,hu,inner x inS,sp,mc]
  have price:=actual_deep_wing_two_variances_pay_shell φ hφ tp lr χ S (fun x=>η (z-x)) (fun x=>η (x-z)) L R speed
    Bp Bp (show 0≤36*V/(k*rad) by positivity) (show 0≤2*B 1*rad⁻¹ from mul_nonneg (mul_nonneg (by norm_num) (bp 1)) (inv_nonneg.mpr rp.le))
    ((smooth.pow 2).of_le (by simp)) SC (ηf.1.continuous.comp (continuous_const.sub continuous_id))
    (ηf.1.continuous.comp (continuous_id.sub continuous_const)) (fun x _=>⟨(ηf.2.1 _).1,(ηf.2.1 _).1⟩)
    (fun x _=>slope x) (fun x _=>caps x) (fun x _=>macro_flank_physical_shell_tail rp hp vp large kp amp near Φ tail jump x)
  obtain ⟨width,restrict⟩:=macro_flank_wing_box rp hp vp large z l r lr
  have left:=(restrict _ ((UC.sub continuous_const).pow 2) (fun x=>sq_nonneg (U x-L))).1
  have right:=(restrict _ ((UC.sub continuous_const).pow 2) (fun x=>sq_nonneg (U x-R))).2
  have w:=mul_le_mul_of_nonneg_left width (sq_nonneg (36*V/(k*rad)))
  have dom:=add_le_add (add_le_add left right) w
  have pos : 0≤(∫ x,η (z-x)*(U x-L)^2)+(∫ x,η (x-z)*(U x-R)^2)+(36*V/(k*rad))^2*(12*rad):=by
    apply add_nonneg (add_nonneg (integral_nonneg (fun _=>mul_nonneg (ηf.2.1 _).1 (sq_nonneg _))) (integral_nonneg (fun _=>mul_nonneg (ηf.2.1 _).1 (sq_nonneg _)))) (by positivity)
  have f : 0≤2*B 1*rad⁻¹:=mul_nonneg (mul_nonneg (by norm_num) (bp 1)) (inv_nonneg.mpr rp.le)
  exact price.trans (mul_le_mul (mul_le_mul_of_nonneg_left (show (2+Z)*V+2*((2+Z)*V)/3≤2*((2+Z)*V) by linarith only [Bp]) f) dom
    (by apply add_nonneg (add_nonneg (intervalIntegral.integral_nonneg lr (fun _ _=>mul_nonneg (ηf.2.1 _).1 (sq_nonneg _))) (intervalIntegral.integral_nonneg lr (fun _ _=>mul_nonneg (ηf.2.1 _).1 (sq_nonneg _)))) (mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg lr (fun _ _=>add_nonneg (ηf.2.1 _).1 (ηf.2.1 _).1))))
    (mul_nonneg f (by linarith only [Bp])))
end KS.Stability
