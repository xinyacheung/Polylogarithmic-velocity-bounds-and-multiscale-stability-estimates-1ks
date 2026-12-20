import KS.Stability.DeepWings.ActualScheduledShortSlope
import KS.Stability.DeepWings.ActualSampleRecenter
import KS.Stability.DeepWings.ActualWingPlatformFields
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- At each point with its short-foot buffer in the same genuine
physical wing, the signed platform slope and the nonnegative depth are
simultaneously controlled. The sample uses the very same platform. -/
theorem macro_flank_phase_platform {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t z rad K : ℝ} (ap : 0<j.a)
    (ht : t∈Ioo j.a j.b) (vp : 0<j.L)
    (cap : ∀ x∈Icc j.u j.v,|physicalKSGalileanVelocity φ hφ j.speed j.epoch t x|≤j.L)
    (lip : ∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,|physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
       physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|) :
    let V:ℝ:=j.L
    let h:=j.age
    let H:=physicalKSGalileanHeight φ hφ j.speed j.epoch t
    let F:=twoFootEnvelopeIn H h j.u j.v
    let S:=2*V^(1-1/24000:ℝ)
    let D:=2*h*S*(V+V)
    MacroFlankRealWingOscillation j t z V h rad →
    ∀ q∈({(z+2*h*V,z+(5/2)*rad),(z-(5/2)*rad,z-2*h*V)} : Set (ℝ×ℝ)),
    Icc q.1 q.2⊆Ioo (j.u+4*h*V) (j.v-4*h*V) →
    ∀ m∈Icc q.1 q.2,
    (∀ x,(∀ y,|y-x|≤4*h*V → y∈Icc q.1 q.2) →
      |deriv F x-deriv F m|≤S ∧ |H x-F x|≤D) ∧
    ∀ r : ℝ,∀ rp : r≠0,
      (∀ y,r⁻¹*(z-y)∈Icc (1:ℝ) 2 → y∈Ioo q.1 q.2 ∧ ∀ x,|x-y|≤4*h*V → x∈Icc q.1 q.2) →
      let lab:=z+j.speed*(t-j.epoch)
      |physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rp) lab) t-
          j.speed-deriv F m|≤S+D*|r|⁻¹*(∫ y,|(schwartzDerivative 1 unitFlankKernel y).re|) := by
  intro V h H F S D audited q hq room m hm
  have hp:=j.hAge
  have tp:=ap.trans ht.1
  have rpos : 0<V:=vp
  have margin : 0≤4*h*V:=by change 0≤4*j.age*V;positivity
  have into (x : ℝ) (hx : x∈Icc q.1 q.2) : x∈Icc j.u j.v:=by
    obtain ⟨l,r⟩:=room hx
    constructor <;> linarith only [l,r,margin]
  have osc:=actual_deep_wing_scheduled_short_slope j tp hp rpos cap audited q hq room
  have point (x : ℝ) (buf : ∀ y,|y-x|≤4*h*V → y∈Icc q.1 q.2) :
      |deriv F x-deriv F m|≤S ∧ |H x-F x|≤D:=by
    have xi:=buf x (by simpa only [sub_self,abs_zero] using margin)
    have bound:=j.wing_platform_fields_from_oscillation (m:=deriv F m) ap ht vp rpos.le room buf hm lip
      (fun y hy=>osc y hy m hm) (fun y hy=>cap y (into y hy))
    have equality:=finiteClippedEnvelopeGap_eq_buffer j.hab j.huv hp j.L.coe_nonneg (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self (room xi)) (j.spaceLip t (Ioo_subset_Icc_self ht))
    have E:=bound.2.2.2.2
    rw [equality] at E
    have sup:=(reverse_joint_local_envelope_derivative H (physicalKSGalileanVelocity φ hφ j.speed j.epoch t)
      j.huv hp vp (j.spaceLip t (Ioo_subset_Icc_self ht))
      (fun y _=>hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y tp) lip (room xi)).2.1 x (into x xi)
    have non : 0≤H x-F x:=sub_nonneg.mpr (by simpa only [sub_self,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero,sub_zero] using sup)
    exact ⟨osc x xi m hm,by rwa [abs_of_nonneg non]⟩
  refine ⟨point,?_⟩
  intro r rp support lab
  have sp : 0≤S:=by dsimp only [S];positivity
  have dp : 0≤D:=by dsimp only [D];positivity
  exact j.wing_actual_sample_platform ap ht (hm.1.trans hm.2) sp dp rp room lip
    (fun y hy=>(support y hy).1) (fun y hy=>by
      obtain ⟨s,d⟩:=point y (support y hy).2
      exact ⟨s,(le_abs_self _).trans d⟩)
end KS.Stability
