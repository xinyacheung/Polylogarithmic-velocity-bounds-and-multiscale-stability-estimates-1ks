import KS.Stability.DeepWings.ActualWingRateInterval
import KS.Stability.DeepWings.ActualSamplePathAC

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The conservative physical rate at each interior time, against
the same two measured wing data as W2. The variance is left in the
time slice, so it can multiply the actual relative L¹, and no
derivative or time integrability of the platform is required. -/
theorem PhysicalFiniteHeightLayer.wing_actual_sample_rate_each_time {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d S D K r B N : ℝ} (ap : 0<j.a)
    (_ab : a≤b) (cd : c≤d) (lo : j.a≤a) (hi : b≤j.b) (Sp : 0≤S) (Dp : 0≤D)
    (rp : r≠0) (Bp : 0≤B)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (lip : ∀ t∈Ioo j.a j.b,∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤K*|y-z|)
    (m x v l u : ℝ → ℝ) (ζ : ℝ → ℝ → ℝ)
    (kernel : ∀ z,|(schwartzDerivative 1 unitFlankKernel z).re|≤B)
    (endpoints : ∀ t∈Icc a b,c≤l t ∧ l t≤u t ∧ u t≤d)
    (support : ∀ t∈Icc a b,∀ y,r⁻¹*(x t-y)∈Icc (1:ℝ) 2 → y∈Ioo (l t) (u t))
    (ζcontinuous : ∀ t∈Icc a b,ContinuousOn (ζ t) (Icc c d))
    (ζpos : ∀ t∈Icc a b,∀ y∈Icc c d,0≤ζ t y)
    (ζone : ∀ t∈Icc a b,∀ y∈Icc (l t) (u t),1≤ζ t y) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let C := fun t => twoFootEnvelopeIn (H t) j.age j.u j.v
    let dN := fun n : ℕ => ∫ y,|(schwartzDerivative n unitFlankKernel y).re|
    let J := fun n => S*(|r|⁻¹)^n*dN n+D*(|r|⁻¹)^(n+1)*dN (n+1)
    let o := fun t => x t+j.speed*(t-j.epoch)
    let ρ := physicalFlankKernel r rp
    let A := fun t z => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ z) t
    let F := fun t => deriv (fun s=>A s (o t)) t+v t*deriv (A t) (o t)
    let Q := fun t => ∫ y in c..d,ζ t y*(U t y-m t)^2
    (∀ t∈Icc a b,∀ y,r⁻¹*(x t-y)∈Icc (1:ℝ) 2 →
      |deriv (C t) y-m t|≤S ∧ H t y-C t y≤D) →
    ∀ t∈Ioo a b, |v t-(m t+j.speed)|≤N → |F t|≤J 4+J 2+N*J 1+B*(|r|⁻¹)^2/2*Q t := by
  intro H U C dN J o ρ A F Q platform
  let L := B*(|r|⁻¹)^2/2
  have lp : 0≤L := by dsimp only [L]; positivity
  have jp (n : ℕ) : 0≤J n := by
    have dnn (k : ℕ) : 0≤dN k := integral_nonneg fun _=>abs_nonneg _
    dsimp only [J]
    positivity
  intro t hT move
  have ht := Ioo_subset_Icc_self hT
  have jht : t∈Ioo j.a j.b := ⟨lo.trans_lt hT.1,hT.2.trans_le hi⟩
  obtain ⟨hl,hm,hu⟩ := endpoints t ht
  have incl : Icc (l t) (u t)⊆Icc c d := fun _ h=>⟨hl.trans h.1,h.2.trans hu⟩
  have J₀ := j.wing_actual_sample_rate ap jht hm Sp Dp rp (incl.trans room)
      (lip t jht) (support t ht) (v t) B Bp kernel (platform t ht)
  let f := fun y => (U t y-m t)^2
  have Uc : Continuous (U t) := by
    change Continuous (fun y=>physicalKSHeightSlope φ hφ t (y+j.speed*(t-j.epoch))-j.speed)
    exact ((physicalKSHeightSlope_space_contDiff_four φ hφ (ap.trans jht.1)).continuous.comp
      (continuous_id.add continuous_const)).sub continuous_const
  have fc : Continuous f := (Uc.sub continuous_const).pow 2
  have qi : IntervalIntegrable (fun y=>ζ t y*f y) volume c d := ((ζcontinuous t ht).mul fc.continuousOn).intervalIntegrable_of_Icc cd
  have mq : (∫ y in l t..u t,f y)≤Q t := by
    refine (intervalIntegral.integral_mono_on hm (fc.intervalIntegrable _ _)
      ((qi.mono_set (by simpa only [uIcc_of_le hm,uIcc_of_le cd] using incl))) (fun y hy=>?_)).trans ?_
    · exact le_mul_of_one_le_left (sq_nonneg _) (ζone t ht y hy)
    · rw [intervalIntegral.integral_of_le hm,show Q t=(∫ y in c..d,ζ t y*f y) from rfl,
        intervalIntegral.integral_of_le cd]
      apply setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le cd).mp qi)
      · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=c) (b:=d))] with y hy
        exact mul_nonneg (ζpos t ht y (Ioc_subset_Icc_self hy)) (sq_nonneg _)
      · exact Filter.Eventually.of_forall (fun y hy=>⟨hl.trans_lt hy.1,hy.2.trans hu⟩)
  have R : |F t|≤J 4+J 2+|v t-(m t+j.speed)| *J 1+
      B*(|r|⁻¹)^2*(∫ y in l t..u t,f y)/2 := J₀
  have h₁ := mul_le_mul_of_nonneg_right move (jp 1)
  have h₂ := mul_le_mul_of_nonneg_left mq lp
  dsimp only [L] at h₂ ⊢
  linarith only [R,h₁,h₂]


/-- The corresponding real sample on the fixed Lipschitz output
trajectory has the same material expression a.e. in physical time. -/
theorem actual_deep_wing_sample_path_flux_ae (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {a b r : ℝ} (ap : 0<a) (rp : r≠0)
    (z : ℝ→ℝ) (K : ℝ≥0) (zL : LipschitzOnWith K z (Icc a b)) :
    let ρ := physicalFlankKernel r rp
    let A := fun t x => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x) t
    ∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioo a b →
      deriv (fun s=>A s (z s)) t=deriv (fun s=>A s (z t)) t+deriv z t*deriv (A t) (z t) := by
  intro ρ A
  filter_upwards [ae_restrict_of_ae zL.ae_differentiableWithinAt_of_mem_real] with t t_d ht
  have d := (t_d (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  exact (actual_deep_wing_sample_along_path φ hφ r rp (ap.trans ht.1) z d.hasDerivAt).deriv

end KS.Stability