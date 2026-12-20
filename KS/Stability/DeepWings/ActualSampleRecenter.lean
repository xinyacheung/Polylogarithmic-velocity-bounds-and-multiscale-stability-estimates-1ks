import KS.Stability.DeepWings.ActualFiniteFlankJetMoment
import KS.Stability.Reverse.JointActualSampleHeight

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The measured physical wing velocity is close to the finite
envelope platform by the signed zero-jet estimate. This bound holds
at each time, independently of the size of the true square variance. -/
theorem PhysicalFiniteHeightLayer.wing_actual_sample_platform {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t l u m S D K r x : ℝ} (ap : 0<j.a)
    (ht : t∈Ioo j.a j.b) (lu : l≤u) (Sp : 0≤S) (Dp : 0≤D) (rp : r≠0)
    (room : Icc l u⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (lip : ∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤K*|y-z|)
    (support : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → y∈Ioo l u) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
    let C := twoFootEnvelopeIn H j.age j.u j.v
    let o := j.speed*(t-j.epoch)
    let ρ := physicalFlankKernel r rp
    let s := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ (x+o)) t
    (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |deriv C y-m|≤S ∧ H y-C y≤D) →
    |s-j.speed-m|≤S+D*|r|⁻¹*(∫ y,|(schwartzDerivative 1 unitFlankKernel y).re|) := by
  intro H C o ρ s platform
  let k := fun y : ℝ => (ρ (x-y)).re
  let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch t
  have M := j.wing_actual_sample_jet_moment ap ht lu Sp Dp rp room lip support 0 platform
  have K₀ := physicalFlankKernel_spec r rp
  have one : (∫ y,|(unitFlankKernel y).re|)=1 := by
    obtain ⟨_,_,p₀,m₀,_⟩ := unitFlankKernel_spec
    simp_rw [abs_of_nonneg (p₀ _)]
    exact m₀
  simp only [schwartzDerivative_coe,iteratedDeriv_zero,pow_zero,pow_one,mul_one,Nat.zero_add,one] at M
  have cap : Integrable k := by
    have kc : Continuous k := Complex.reCLM.continuous.comp
      (ρ.continuous.comp (continuous_const.sub continuous_id))
    have kr : HasCompactSupport k := HasCompactSupport.intro (K:=Icc l u) isCompact_Icc
      (fun y hy=>by
        change (ρ (x-y)).re=0
        rw [show ρ (x-y)=0 from K₀.2.2.2.2 _
          (fun h=>hy (Ioo_subset_Icc_self (support y h))),Complex.zero_re])
    exact kc.integrable_of_hasCompactSupport kr
  have mass : (∫ y,k y)=1 :=
    (integral_sub_left_eq_self (fun q : ℝ=>(ρ q).re) volume x).trans K₀.2.2.2.1
  have uc : Continuous U := by
    change Continuous (fun y=>physicalKSHeightSlope φ hφ t (y+o)-j.speed)
    exact (((physicalKSHeightSlope_space_contDiff_four φ hφ (ap.trans ht.1)).continuous.comp
      (continuous_id.add continuous_const)).sub continuous_const)
  have sam : s=∫ y,k y*(U y+j.speed) := by
    dsimp only [s, physicalKSFlankSample]
    simp_rw [centeredLinearizedHeightKernel_apply]
    have tr := integral_add_right_eq_self (μ:=volume) (fun y : ℝ=>(ρ (x+o-y)).re*physicalKSHeightSlope φ hφ t y) o
    rw [←tr]
    apply integral_congr_ae
    filter_upwards with y
    change (ρ (x+o-(y+o))).re*physicalKSHeightSlope φ hφ t (y+o)=
      (ρ (x-y)).re*(physicalKSHeightSlope φ hφ t (y+o)-j.speed+j.speed)
    rw [show x+o-(y+o)=x-y by ring,sub_add_cancel]
  have contk : Continuous k := Complex.reCLM.continuous.comp
      (ρ.continuous.comp (continuous_const.sub continuous_id))
  have gI : Integrable (fun y=>k y*(U y+j.speed)) := by
    apply (contk.mul (uc.add continuous_const)).integrable_of_hasCompactSupport
    exact (HasCompactSupport.intro (K:=Icc l u) isCompact_Icc (fun y hy=>by
      change (ρ (x-y)).re=0
      rw [show ρ (x-y)=0 from K₀.2.2.2.2 _
        (fun h=>hy (Ioo_subset_Icc_self (support y h))),Complex.zero_re])).mul_right
  have ids : (∫ y,k y*(U y-m))=s-j.speed-m := by
    have eq (y : ℝ) : k y*(U y-m)=k y*(U y+j.speed)-k y*(j.speed+m) := by ring
    simp_rw [eq]
    rw [integral_sub gI (cap.mul_const _),integral_mul_const,mass,one_mul,←sam]
    ring
  simp only [schwartzDerivative_coe]
  change |∫ y,k y*(U y-m)|≤S+D*|r|⁻¹*(∫ y,|(iteratedDeriv 1 (⇑unitFlankKernel) y).re|) at M
  rwa [ids] at M

end KS.Stability
