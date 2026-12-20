import KS.Stability.Flanks.JumpFlux
import KS.Stability.DeepWings.ActualSamplePathAC
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

theorem macro_flank_lip_of_ac (F:ℝ→ℝ) {a b C:ℝ} (ab:a≤b) (c0:0≤C)
    (ac:AbsolutelyContinuousOnInterval F a b) (rate:∀ᵐ t:ℝ,t∈Icc a b → |deriv F t|≤C) :
    LipschitzOnWith ⟨C,c0⟩ F (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  have inside:uIcc u t⊆Icc a b:=by
    intro x hx;exact ⟨(le_min hu.1 ht.1).trans hx.1,hx.2.trans (max_le hu.2 ht.2)⟩
  have sub:=ac.mono (show uIcc u t⊆uIcc a b by rwa [uIcc_of_le ab])
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=u) (b:=t) (f:=deriv F)
    (rate.mono (fun x hx hh=>hx (inside ⟨hh.1.le,hh.2⟩)))
  rw [sub.integral_deriv_eq_sub] at H
  exact H

theorem macro_flank_sample_path_lip (φ:H1) (hφ:star (h1ToL2 φ)=h1ToL2 φ) {r a b V:ℝ}
    (hr:r≠0) (large:1≤|r|) (v1:1≤V) (ap:0<a) (ab:a≤b) (platform epoch:ℝ) (Y:ℝ→ℝ)
    (lip:∀ t∈Icc a b,∀ u∈Icc a b,|Y t-Y u|≤V*|t-u|)
    (cap:∀ t∈Icc a b,∀ y,r⁻¹*(Y t+platform*(t-epoch)-y)∈Icc (1:ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y-platform|≤V) :
    let z:=fun t=>Y t+platform*(t-epoch)
    let A:=fun t=>physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) (z t)) t
    let C:=macroFlankJumpConstant*V^2/|r|
    LipschitzOnWith ⟨C,by exact div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) (abs_nonneg _)⟩ A (Icc a b) := by
  intro z A C
  have v0:0≤V:=by linarith
  have c0:0≤C:=div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) (abs_nonneg _)
  let K:ℝ≥0:=⟨V+|platform|,by positivity⟩
  have yL : LipschitzOnWith ⟨V,v0⟩ Y (Icc a b):=LipschitzOnWith.of_dist_le_mul (fun t ht u hu=>lip t ht u hu)
  have zL : LipschitzOnWith K z (Icc a b):=by
    apply LipschitzOnWith.of_dist_le_mul;intro t ht u hu
    change |z t-z u|≤(V+|platform|)*|t-u|
    have diff:z t-z u=(Y t-Y u)+platform*(t-u):=by dsimp only [z];ring
    rw [diff,add_mul];apply (abs_add_le ..).trans;rw [abs_mul]
    exact add_le_add (lip t ht u hu) le_rfl
  let R:=K*(b-a)
  have R0 : 0≤R:=mul_nonneg K.coe_nonneg (sub_nonneg.mpr ab)
  have zr : MapsTo z (Icc a b) (Icc (z a-R) (z a+R)):=by
    intro t ht
    have H:=zL.dist_le_mul t ht a ⟨le_rfl,ab⟩
    change |z t-z a|≤(K:ℝ)*|t-a| at H
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at H
    have cap':(K:ℝ)*(t-a)≤R:=mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) K.coe_nonneg
    obtain ⟨lo,up⟩:=abs_le.mp (H.trans cap');exact ⟨by linarith,by linarith⟩
  have ac:=actual_deep_wing_sample_path_ac φ hφ r hr ap ab (show z a-R≤z a+R by linarith) z K zL zr
  apply macro_flank_lip_of_ac A ab c0 ac
  have Yac : AbsolutelyContinuousOnInterval Y a b:=by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=⟨V,v0⟩);rwa [uIcc_of_le ab]
  filter_upwards [Yac.ae_differentiableAt,Measure.ae_ne (volume:Measure ℝ) a,Measure.ae_ne (volume:Measure ℝ) b] with t hd na nb
  intro ht
  have interior:t∈Ioo a b:=⟨lt_of_le_of_ne ht.1 na.symm,lt_of_le_of_ne ht.2 nb⟩
  have ydiff:=hd (by rwa [uIcc_of_le ab])
  have speed:=norm_deriv_le_of_lipschitzOn (Icc_mem_nhds interior.1 interior.2) yL
  change ‖deriv Y t‖≤V at speed
  rw [Real.norm_eq_abs] at speed
  have Z:HasDerivAt z (deriv Y t+platform) t:=by
    simpa [z,Pi.add_def] using ydiff.hasDerivAt.add (((hasDerivAt_id t).sub_const epoch).const_mul platform)
  have dz:=actual_deep_wing_sample_along_path φ hφ r hr (ap.trans_le ht.1) z Z
  change |deriv (fun s=>physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) (z s)) s) t|≤C
  rw [dz.deriv]
  exact macro_flank_path_flux φ hφ hr large v1 (ap.trans_le ht.1) (z t) _ platform
    (by rw [add_sub_cancel_right];exact speed) (cap t ht)

end KS.Stability
