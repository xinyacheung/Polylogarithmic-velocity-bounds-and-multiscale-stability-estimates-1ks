import KS.Stability.DeepWings.ActualRealObjectiveLip
open Set MeasureTheory Filter SchwartzMap
open scoped ContDiff
namespace KS.Stability

theorem macro_flank_frozen_objective_continuous {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {a b l r q : ℝ} (ap : 0<a) (m A k Φ : ℝ→ℝ) (χ : ℝ→ℝ→ℝ)
    (mc : ContinuousOn m (Icc a b)) (ac : ContinuousOn A (Icc a b)) (kc : ContinuousOn k (Icc a b))
    (fc : Continuous Φ) (xc : ContinuousOn (Function.uncurry χ) (Icc a b ×ˢ (univ:Set ℝ))) :
    let U:=physicalKSHeightSlope φ hφ
    let F:=fun t x=>χ t x*(U t x-(m t+A t*Φ (k t*(x-q))))^2/2
    ContinuousOn (Function.uncurry F) (Ioo a b ×ˢ Icc l r) := by
  intro U F
  let R:=Ioo a b ×ˢ Icc l r
  have mapt : MapsTo (fun y : ℝ×ℝ=>y.1) R (Icc a b):=fun _ h=>Ioo_subset_Icc_self h.1
  have hm:=mc.comp continuous_fst.continuousOn mapt
  have ha:=ac.comp continuous_fst.continuousOn mapt
  have hk:=kc.comp continuous_fst.continuousOn mapt
  have hu : ContinuousOn (Function.uncurry U) R:=by
    have H:=physicalKS_slope_joint_jet φ hφ 0 (by decide)
    apply (show ContinuousOn (Function.uncurry U) (Ioi (0:ℝ) ×ˢ (univ:Set ℝ)) from by simpa only [U,Function.uncurry_def,iteratedDeriv_zero] using H).mono
    exact fun y hy=>⟨ap.trans hy.1.1,mem_univ _⟩
  have hχ:=xc.mono (show R⊆Icc a b ×ˢ (univ:Set ℝ) from fun y hy=>⟨mapt hy,mem_univ _⟩)
  exact (hχ.mul ((hu.sub (hm.add (ha.mul (fc.comp_continuousOn (hk.mul (continuous_snd.continuousOn.sub continuousOn_const)))))).pow 2)).div_const _

theorem macro_flank_frozen_source_continuous {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {t speed dm da : ℝ} (tp : 0<t) (ψ S B : ℝ→ℝ) (sc : ContDiff ℝ 4 ψ) (fc : Continuous S) (bc : Continuous B) :
    let U:=physicalKSHeightSlope φ hφ t
    let V:=fun x=>U x-S x
    let χ:=ψ*ψ
    Continuous (fun x=>(-speed*deriv χ x)*(V x)^2/2+χ x*V x*
      (-iteratedDeriv 4 U x-iteratedDeriv 2 U x-U x*deriv U x-(dm+da*B x))) := by
  intro U V χ
  have uc : ContDiff ℝ 4 U:=physicalKSHeightSlope_space_contDiff_four φ hφ tp
  have vc : Continuous V:=uc.continuous.sub fc
  have χc : ContDiff ℝ 4 χ:=sc.mul sc
  have dχ:=χc.continuous_deriv (by decide)
  have d4:=uc.continuous_iteratedDeriv 4 (by decide)
  have d2:=uc.continuous_iteratedDeriv 2 (by decide)
  have d1:=uc.continuous_deriv (by decide)
  exact (((continuous_const.mul dχ).mul (vc.pow 2)).div_const _).add (((χc.continuous.mul vc).mul
    (((d4.neg.sub d2).sub (uc.continuous.mul d1)).sub (continuous_const.add (continuous_const.mul bc)))))
end KS.Stability
