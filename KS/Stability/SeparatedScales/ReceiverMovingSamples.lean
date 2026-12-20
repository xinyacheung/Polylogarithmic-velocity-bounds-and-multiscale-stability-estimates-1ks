import KS.Stability.PhysicalSpace.FlankJointFields
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- Continuity of the two measured flanks along an actual compact path. -/
theorem separated_scale_receiver_moving_samples {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {a b l u:ℝ} (ap:0<a) (ab:a≤b) (lu:l≤u) (z:ℝ→ℝ)
    (zc:ContinuousOn z (Icc a b)) (inside:MapsTo z (Icc a b) (Icc l u))
    {rad:ℝ} (rp:0<rad) :
    ContinuousOn (fun t=>physicalTwoFlankCenter φ hφ rad rp t (z t)) (Icc a b) ∧
    ContinuousOn (fun t=>physicalTwoFlankHalfJump φ hφ rad rp t (z t)) (Icc a b) := by
  have samples(r:ℝ)(rz:r≠0): ContinuousOn (fun t=>physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rz) (z t)) t) (Icc a b):=by
    let V:=fun t x=>physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rz) x) t
    let F:ℝ×ℝ→ℝ:=fun p=>V p.1 p.2
    have H:ContinuousOn F (Icc a b ×ˢ Icc l u):=by
      simpa only [F,V,iteratedDeriv_zero] using (physicalFlank_joint_fields_on_rect φ hφ r rz ap ab lu).1 0
    have map:MapsTo (fun t:ℝ=>(t,z t)) (Icc a b) (Icc a b ×ˢ Icc l u):=fun t ht=>⟨ht,inside ht⟩
    have hc:ContinuousOn (fun t:ℝ=>(t,z t)) (Icc a b):=continuous_id.continuousOn.prodMk zc
    have J:=ContinuousOn.comp (g:=F) (f:=fun t:ℝ=>(t,z t)) H hc map
    exact J
  exact ⟨((samples _ rp.ne').add (samples _ (neg_ne_zero.mpr rp.ne'))).div_const 2,
    ((samples _ rp.ne').sub (samples _ (neg_ne_zero.mpr rp.ne'))).div_const 2⟩

end KS.Stability
