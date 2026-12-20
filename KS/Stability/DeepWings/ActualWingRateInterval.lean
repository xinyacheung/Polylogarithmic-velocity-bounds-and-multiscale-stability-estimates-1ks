import KS.Stability.DeepWings.ActualWingSampleRate

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Integrate the material flux of the same physical receiver over an
isolation window. A smooth wing weight can pay the unsigned flux
through the actual variance on a larger rectangle. -/
theorem PhysicalFiniteHeightLayer.wing_actual_sample_rate_interval {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d S D K r B N : ℝ} (ap : 0<j.a)
    (ab : a≤b) (cd : c≤d) (lo : j.a<a) (hi : b<j.b) (Sp : 0≤S) (Dp : 0≤D)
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
    (ζone : ∀ t∈Icc a b,∀ y∈Icc (l t) (u t),1≤ζ t y)
    (move : ∀ t∈Icc a b,|v t-(m t+j.speed)|≤N) :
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
    IntervalIntegrable F volume a b → IntervalIntegrable Q volume a b →
    (∫ t in a..b,|F t|)≤(b-a)*(J 4+J 2+N*J 1)+B*(|r|⁻¹)^2/2*(∫ t in a..b,Q t) := by
  intro H U C dN J o ρ A F Q platform fI qI
  let L := B*(|r|⁻¹)^2/2
  have lp : 0≤L := by dsimp only [L]; positivity
  have jp (n : ℕ) : 0≤J n := by
    have dnn (k : ℕ) : 0≤dN k := integral_nonneg fun _=>abs_nonneg _
    dsimp only [J]
    positivity
  have tpay (t : ℝ) (ht : t∈Icc a b) : |F t|≤J 4+J 2+N*J 1+L*Q t := by
    have jht : t∈Ioo j.a j.b := ⟨lo.trans_le ht.1,ht.2.trans_lt hi⟩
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
    have h₁ := mul_le_mul_of_nonneg_right (move t ht) (jp 1)
    have h₂ := mul_le_mul_of_nonneg_left mq lp
    dsimp only [L] at h₂ ⊢
    linarith only [R,h₁,h₂]
  have pay := intervalIntegral.integral_mono_on ab fI.abs
    ((intervalIntegrable_const (c:=J 4+J 2+N*J 1)).add (qI.const_mul L)) tpay
  rw [intervalIntegral.integral_add intervalIntegrable_const (qI.const_mul L),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at pay
  simpa only [smul_eq_mul] using pay

end KS.Stability
