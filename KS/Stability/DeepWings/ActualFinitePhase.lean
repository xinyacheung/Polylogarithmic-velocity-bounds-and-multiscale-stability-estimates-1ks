import KS.Stability.Reverse.JointFiniteStripPhase
import KS.Stability.DeepWings.ActualWingPlatformFields

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Quantitative phase localization for the true physical objective,
using the two wings of the *finite* short-age layer. The lab position
of that objective is the Galilean marker plus the physical shift.
Only the envelope on the protected strips is used. -/
theorem PhysicalFiniteHeightLayer.wing_actual_finite_phase {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t a k m z c W R g M D Z K : ℝ}
    (jp : 0<j.a) (ht : t∈Ioo j.a j.b) (Lp : 0<j.L)
    (room : Icc (z-R) (z+R)⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (lip : ∀ y∈Ioo j.u j.v,∀ w∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t w|≤K*|y-w|)
    (ap : 0<a) (kp : 0<k) (cp : 0≤c) (cW : c≤W) (wp : 0<W)
    (WR : W≤R) (gp : 0<g) (mp : 0≤M) (dp : 0≤D) (zp : 0≤Z)
    (Φ χ : ℝ→ℝ) (cf : Continuous Φ) (cw : ContDiff ℝ 1 χ)
    (ck : HasCompactSupport χ) (range : ∀ x,χ x∈Icc (0:ℝ) 1) (wave : ∀ y,|Φ y|≤Z) :
    let U := physicalKSHeightSlope φ hφ t
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
    let F := twoFootEnvelopeIn H j.age j.u j.v
    let o := j.speed*(t-j.epoch)
    let zlab := z+o
    let Q := fun Y => ∫ x,χ x*(U x-m-a*Φ (k*(x-Y)))^2
    let C := a*(2*M+a*(Z+1))*k⁻¹*(∫ y,|Φ y-(if y≤0 then 1 else -1)|)
    let T := 2+∫ x,|deriv χ x|
    let E := (M+g)*c+D*T
    (∀ x,|x-zlab|≤W → χ x=1) → (∀ x,R< |x-zlab| → χ x=0) →
    Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) →
    (∀ x,χ x≠0 → |U x-m|≤M) →
    (∀ y,c≤ |y-z| → |y-z|≤R → |H y-F y|≤D) →
    (∀ y∈Icc (z+c) (z+R),χ (y+o)≠0 → g≤m-j.speed-deriv F y) →
    (∀ y∈Icc (z-R) (z-c),χ (y+o)≠0 → g≤deriv F y-(m-j.speed)) →
    2*C<4*a*(g*W-E) →
    (∃ ξ,∀ y,Q ξ≤Q y) ∧
      ∀ ξ,Q ξ≤Q zlab → |ξ-zlab|<W ∧ 4*a*g*|ξ-zlab|≤4*a*E+2*C := by
  intro U H F o zlab Q C T E flat off dint cap depth right left high
  have tp := jp.trans ht.1
  let V := physicalKSGalileanVelocity φ hφ j.speed j.epoch t
  let P := fun x => deriv F (x-o)+j.speed
  let Δ := fun x => H (x-o)-F (x-o)
  have SL := finiteTwoFoot_local_slope_lipschitz j.huv j.hAge j.L.coe_nonneg
    (j.spaceLip t (Ioo_subset_Icc_self ht))
    (fun x _=>hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t x tp)
    lip
  have within (x : ℝ) (hx : x∈Icc (zlab-R) (zlab+R)) : x-o∈Icc (z-R) (z+R) :=
    ⟨by have A := hx.1; dsimp only [zlab] at A; linarith only [A],
     by have A := hx.2; dsimp only [zlab] at A; linarith only [A]⟩
  have pc : ContinuousOn P (Icc (zlab-R) (zlab+R)) := by
    have q : LipschitzOnWith ⟨max K j.age⁻¹,le_max_of_le_right (inv_nonneg.mpr j.hAge.le)⟩
        (deriv F) (Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      change |deriv F x-deriv F y|≤max K j.age⁻¹*|x-y|
      exact SL.2 x hx y hy
    exact (q.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      (fun x hx=>room (within x hx))).add continuousOn_const
  have dd (x : ℝ) (hx : |x-zlab|≤R) : HasDerivAt Δ (U x-P x) x := by
    have xx : x∈Icc (zlab-R) (zlab+R) := by
      obtain ⟨bl,br⟩:=abs_le.mp hx
      exact ⟨by linarith only [bl],by linarith only [br]⟩
    have T₀ := reverse_joint_local_envelope_derivative H V j.huv j.hAge Lp
      (j.spaceLip t (Ioo_subset_Icc_self ht))
      (fun y _=>hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y tp)
      lip (room (within x xx))
    have D₀ := T₀.1.comp x ((hasDerivAt_id x).sub_const o)
    change HasDerivAt Δ ((V (x-o)-deriv F (x-o))*1) x at D₀
    convert D₀ using 1
    dsimp only [U,P,V,physicalKSGalileanVelocity,o]
    rw [show x-j.speed*(t-j.epoch)+j.speed*(t-j.epoch)=x by ring]
    ring
  have abs_id (x : ℝ) : |x-o-z|=|x-zlab| := by
    rw [show x-o-z=x-zlab by dsimp only [zlab]; ring]
  apply reverse_joint_finite_strip_phase φ hφ P Δ tp ap kp cp cW wp WR gp mp dp zp
    Φ χ cf cw ck range flat off wave dint cap pc (fun x _ hx=>dd x hx)
  · intro x xl xr
    exact depth (x-o) (by rwa [abs_id]) (by rwa [abs_id])
  · intro x hx hχ
    have h : x-o∈Icc (z+c) (z+R) := by
      have l := hx.1; have r := hx.2
      dsimp only [zlab] at l r
      exact ⟨by linarith only [l],by linarith only [r]⟩
    have q := right (x-o) h (by rwa [sub_add_cancel])
    dsimp only [P]; linarith only [q]
  · intro x hx hχ
    have h : x-o∈Icc (z-R) (z-c) := by
      have l := hx.1; have r := hx.2
      dsimp only [zlab] at l r
      exact ⟨by linarith only [l],by linarith only [r]⟩
    have q := left (x-o) h (by rwa [sub_add_cancel])
    dsimp only [P]; linarith only [q]
  · exact high

end KS.Stability
