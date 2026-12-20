import KS.Stability.JointWalls.NodalClipVariation
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The near-zero part of the original physical pressure, tested on
the actual clamped H² profile. Its controlling integral is the same
profile's mixed slope/curvature and counts no individual zeros. -/
theorem joint_wall_nodal_core_pressure (U Y : ℝ→ℝ) {a b ℓ p V : ℝ}
    (ord : a≤b) (lp : 0<ℓ) (vp : 0≤V) (cu : ContDiff ℝ 1 U) (cy : ContDiff ℝ 1 Y)
    (ac : AbsolutelyContinuousOnInterval (deriv Y) a b) (ya : Y a=0) (yb : Y b=0)
    (cap : ∀ x∈Icc a b,|U x-p|≤V) :
    let v:=deriv Y
    let F:=fun x=>min ((Y x)^2) ((ℓ*v x)^2)
    |(∫ x in a..b,deriv U x*F x)/2|≤2*V*ℓ^2*(∫ x in a..b,|v x*deriv v x|) := by
  intro v F
  let d:=fun x=>jointWallNodalClip (Y x) (ℓ*v x)
  let G:=fun x=>d x*|d x|
  have fe : F=fun x=>(d x)^2:=funext (fun x=>(joint_wall_nodal_clip_sq ..).symm)
  obtain ⟨cf,cg⟩:=joint_wall_nodal_clip_ac (ℓ:=ℓ) cy.contDiffOn.absolutelyContinuousOnInterval ac
  change AbsolutelyContinuousOnInterval (fun x=>(d x)^2) a b at cf
  rw [←fe] at cf
  change AbsolutelyContinuousOnInterval G a b at cg
  have zero {x : ℝ} (h : Y x=0) : F x=0 ∧ G x=0:=by
    have e : F x=0:=by change min ((Y x)^2) ((ℓ*v x)^2)=0;rw [h];simp [sq_nonneg]
    have s : d x=0:=by rw [fe] at e;exact (sq_eq_zero_iff).mp e
    exact ⟨e,by simp [G,s]⟩
  have mix : IntervalIntegrable (fun x=>|v x*deriv v x|) volume a b:=
    (ac.intervalIntegrable_deriv.continuousOn_mul ac.continuousOn).abs
  have H:=intervalIntegral.integral_mono_ae_restrict ord cf.intervalIntegrable_deriv.abs
    (cg.intervalIntegrable_deriv.add (mix.const_mul (4*ℓ^2))) (by
      apply (ae_restrict_iff' measurableSet_Icc).2
      filter_upwards [ac.ae_differentiableAt,cf.ae_differentiableAt,cg.ae_differentiableAt] with x dx fx gx hx
      have ux : x∈uIcc a b:=by rwa [uIcc_of_le ord]
      have r:=joint_wall_nodal_clip_variation Y lp (cy.differentiable (by decide) x) (dx ux)
      change DifferentiableAt ℝ (fun x=>(d x)^2) x → DifferentiableAt ℝ G x →
        |deriv (fun x=>(d x)^2) x|≤deriv G x+4*ℓ^2*|v x*deriv v x| at r
      rw [←fe] at r
      exact r (fx ux) (gx ux))
  change (∫ x in a..b,|deriv F x|)≤∫ x in a..b,deriv G x+4*ℓ^2*|v x*deriv v x| at H
  rw [intervalIntegral.integral_add cg.intervalIntegrable_deriv (mix.const_mul _),intervalIntegral.integral_const_mul,
    cg.integral_deriv_eq_sub,(zero ya).2,(zero yb).2,sub_self,zero_add] at H
  let W:=fun x=>U x-p
  have cw : ContDiff ℝ 1 W:=cu.sub contDiff_const
  have wd (x : ℝ) : deriv W x=deriv U x:=((cu.differentiable (by decide) x).hasDerivAt.sub_const p).deriv
  have ip:=cf.integral_mul_deriv_eq_deriv_mul cw.contDiffOn.absolutelyContinuousOnInterval
  simp_rw [wd] at ip
  simp only [(zero ya).1,(zero yb).1,zero_mul,sub_zero,zero_sub] at ip
  have sw : (∫ x in a..b,deriv U x*F x)= -(∫ x in a..b,deriv F x*W x):=by
    rw [show (fun x=>deriv U x*F x)=(fun x=>F x*deriv U x) by funext x;ring]
    exact ip
  have tog:=intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=fun x=>deriv F x*W x) ord
  have bound:=intervalIntegral.integral_mono_on (μ:=volume) ord
    ((cf.intervalIntegrable_deriv.mul_continuousOn cw.continuous.continuousOn).abs)
    (cf.intervalIntegrable_deriv.abs.const_mul V) (fun x hx=>by
      change |deriv F x*W x|≤V*|deriv F x|
      rw [abs_mul,mul_comm V]
      exact mul_le_mul_of_nonneg_left (cap x hx) (abs_nonneg _))
  change (∫ x in a..b,|deriv F x*W x|)≤∫ x in a..b,V*|deriv F x| at bound
  rw [intervalIntegral.integral_const_mul] at bound
  rw [sw,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  nlinarith only [tog,bound,mul_le_mul_of_nonneg_left H vp]
end KS.Stability