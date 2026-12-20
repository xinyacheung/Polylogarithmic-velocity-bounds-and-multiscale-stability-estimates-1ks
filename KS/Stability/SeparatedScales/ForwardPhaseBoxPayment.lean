import KS.Stability.SeparatedScales.ForwardPhaseJointFrozen
import KS.Stability.Flanks.ShapeCutoff
open Set MeasureTheory Metric
namespace KS.Stability.ForwardPhase

noncomputable def rankMoment (Φ:ℝ→ℝ):ℝ:=(∫ x,|deriv Φ x|)+(∫ x,|x| *|deriv Φ x|)+(∫ x,|x|^2*|deriv Φ x|)

theorem boxed_payment {Φ:ℝ→ℝ} (payment:ForwardPhysicalRankPayment Φ) (cf:ContDiff ℝ 2 Φ)
    {φ:H1} {hφ} {t k ξ m c d A L:ℝ} (ht:0<t) (kp:0<k) (cd:c≤d) (ap:0≤A) (lp:0<L)
    (ψ:ℝ→ℝ) (cw:ContDiff ℝ 2 ψ) (ck:HasCompactSupport ψ) (pp:∀ x,0≤ψ x)
    (support:tsupport ψ⊆Icc c d):
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun q x=>m+k^3*Φ (k*(x-q))
    let g:=fun x=>ψ x*(U x-S ξ x)
    let G:=fun q=>∫ x in c..d,ψ x^2*(U x-S q x)^2/2
    sInf (range G)=G ξ → (∀ y,|ψ (ξ+k⁻¹*y)-ψ ξ|≤L*|y|) →
    (∀ x∈Icc c d,ψ x≠0 → |U x-S ξ x|≤A) →
    0.19*(∫ x in c..d,(iteratedDeriv 2 g x)^2)≤
      (∫ x in c..d,(iteratedDeriv 2 g x)^2+deriv (S ξ) x*g x^2/2)+(k^3/4)*(A*L*rankMoment Φ)^2:=by
  intro U S g G attained lip amp
  have loc (f:ℝ→ℝ) (out:∀ x,x∉Icc c d → f x=0):(∫ x in c..d,f x)=∫ x,f x:=by
    rw [intervalIntegral.integral_of_le cd,←integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero out
  have ψout (x:ℝ) (hx:x∉Icc c d):ψ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (support h))
  have gsup:tsupport g⊆Icc c d:=tsupport_mul_subset_left.trans support
  have gout (x:ℝ) (hx:x∉Icc c d):g x=0 ∧ deriv (deriv g) x=0:=by
    have H:x∉tsupport g:=fun h=>hx (gsup h)
    exact ⟨image_eq_zero_of_notMem_tsupport H,deriv_of_notMem_tsupport (fun h=>H (tsupport_deriv_subset h))⟩
  have GE (q:ℝ):G q=(∫ x,ψ x^2*(U x-S q x)^2)/2:=by
    change (∫ x in c..d,ψ x^2*(U x-S q x)^2/2)=_
    rw [loc _ (fun x hx=>by rw [ψout x hx];ring),integral_div]
  have low:BddBelow (range G):=by
    refine ⟨0,?_⟩;rintro _ ⟨q,rfl⟩;rw [GE];apply div_nonneg (integral_nonneg (fun _=>by positivity)) (by norm_num)
  have min (q:ℝ): (∫ x,ψ x^2*(U x-S ξ x)^2)≤∫ x,ψ x^2*(U x-S q x)^2:=by
    have H:=csInf_le low (mem_range_self q)
    rw [attained,GE,GE] at H;linarith
  have P:=payment (φ:=φ) (hφ:=hφ) (ξ:=ξ) (m:=m) ht kp ap lp ψ cw ck pp min
    (fun y=>by simpa only [mul_zero,add_zero] using lip y)
    (fun x hx=>amp x (by by_contra h;exact hx (ψout x h)) hx)
  have reg:ContDiff ℝ 2 U:=(physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by decide)
  have sreg:ContDiff ℝ 2 (S ξ):=contDiff_const.add (contDiff_const.mul (cf.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have gR:ContDiff ℝ 2 g:=cw.mul (reg.sub sreg)
  have g1:ContDiff ℝ 1 (deriv g):=gR.deriv'
  have ci:IntervalIntegrable (fun x=>(deriv (deriv g) x)^2) volume c d:=((g1.continuous_deriv (by decide)).pow 2).intervalIntegrable ..
  have si:IntervalIntegrable (fun x=>deriv (S ξ) x*g x^2/2) volume c d:=(((sreg.continuous_deriv (by decide)).mul (gR.continuous.pow 2)).div_const _).intervalIntegrable ..
  have lc:=loc (fun x=>(deriv (deriv g) x)^2) (fun x hx=>by rw [(gout x hx).2];norm_num)
  have ls:=loc (fun x=>deriv (S ξ) x*g x^2/2) (fun x hx=>by rw [(gout x hx).1];ring)
  simp only [show ∀ x,iteratedDeriv 2 g x=deriv (deriv g) x by intro x;rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]]
  rw [intervalIntegral.integral_add ci si,lc,ls,integral_div]
  exact P
end KS.Stability.ForwardPhase
