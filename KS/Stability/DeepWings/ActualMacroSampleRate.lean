import KS.Stability.DeepWings.ActualTwoFlankPointwiseRate

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

private theorem PhysicalFiniteHeightLayer.wing_actual_sample_rate_interior {φ : H1} {hφ}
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
    (∀ t∈Ioo a b,∀ y,r⁻¹*(x t-y)∈Icc (1:ℝ) 2 →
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
      (lip t jht) (support t ht) (v t) B Bp kernel (platform t hT)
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


/-- The conservative derivative of either original moving sample.
The projected-height defect is used at its actual wing size
`4 h V S`, so the fourth-order current also has a factor `S`.
The physical lab drift cancels before the estimate. -/
theorem PhysicalFiniteHeightLayer.wing_actual_rate_at_macro_scale {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d r K S B : ℝ} (ap : 0<j.a)
    (ab : a≤b) (cd : c≤d) (lo : j.a≤a) (hi : b≤j.b) (v1 : 1≤(j.L:ℝ))
    (r1 : 1≤|r|) (wide : 4*j.age*(j.L:ℝ)≤|r|) (Sp : 0≤S) (Bp : 0≤B)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (lip : ∀ t∈Ioo j.a j.b,∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤K*|y-z|)
    (m Z l u : ℝ→ℝ) (ZL : LipschitzOnWith j.L Z (Icc a b))
    (mcap : ∀ t∈Icc a b,|m t|≤j.L)
    (ζ : ℝ→ℝ→ℝ)
    (kernel : ∀ y,|(schwartzDerivative 1 unitFlankKernel y).re|≤B)
    (ends : ∀ t∈Icc a b,c≤l t ∧ l t≤u t ∧ u t≤d)
    (support : ∀ t∈Icc a b,∀ y,r⁻¹*(Z t-y)∈Icc (1:ℝ) 2 → y∈Ioo (l t) (u t))
    (ζC : ∀ t∈Icc a b,ContinuousOn (ζ t) (Icc c d))
    (ζp : ∀ t∈Icc a b,∀ y∈Icc c d,0≤ζ t y)
    (ζone : ∀ t∈Icc a b,∀ y∈Icc (l t) (u t),1≤ζ t y) :
    let V : ℝ := j.L
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let D := 4*j.age*V*S
    let P := fun t=>twoFootEnvelopeIn (H t) j.age j.u j.v
    let dN := fun n : ℕ=>∫ y,|(schwartzDerivative n unitFlankKernel y).re|
    let C₀ := 2*((dN 4+dN 5)+(dN 2+dN 3)+(dN 1+dN 2))
    let lab := fun t=>Z t+j.speed*(t-j.epoch)
    let rp : r≠0 := by intro h; rw [h,abs_zero] at r1; linarith
    let A := fun t=>physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r rp) (lab t)) t
    let Q := fun t=>∫ y in c..d,ζ t y*(U t y-m t)^2
    (∀ t∈Ioo a b,∀ y,r⁻¹*(Z t-y)∈Icc (1:ℝ) 2 →
      |deriv (P t) y-m t|≤S ∧ H t y-P t y≤D) →
    ∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioo a b →
      |deriv A t|≤C₀*V*S/|r|+(B*(|r|⁻¹)^2/2)*Q t := by
  intro V H U D P dN C₀ lab rp A Q hp
  have labL : LipschitzOnWith (j.L+‖j.speed‖₊) lab (Icc a b) := by
    have lin : LipschitzWith ‖j.speed‖₊ (fun t : ℝ=>j.speed*(t-j.epoch)) :=
      LipschitzWith.of_dist_le_mul (by
        intro x y
        simp only [Real.dist_eq,coe_nnnorm,Real.norm_eq_abs]
        rw [show j.speed*(x-j.epoch)-j.speed*(y-j.epoch)=j.speed*(x-y) by ring,abs_mul])
    exact ZL.add lin.lipschitzOnWith
  have time := actual_deep_wing_sample_path_flux_ae φ hφ (ap.trans_le lo) rp lab _ labL
  have raw := j.wing_actual_sample_rate_interior (N:=2*V) ap ab cd lo hi Sp
    (show 0≤D by exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) j.hAge.le) j.L.coe_nonneg) Sp) rp Bp room lip m Z (deriv lab) l u ζ
    kernel ends support ζC ζp ζone hp
  have dr : D≤|r| * S := mul_le_mul_of_nonneg_right wide Sp
  have rr : 0 < |r| := zero_lt_one.trans_le r1
  let R := |r|⁻¹
  have R0 : 0≤R := inv_nonneg.mpr (abs_nonneg _)
  have R1 : R≤1 := inv_le_one_of_one_le₀ r1
  have D1 : D*R≤S := by rw [show D*R=D/|r| by rfl]; exact (div_le_iff₀ rr).2 (by simpa only [mul_comm] using dr)
  have JP (n : ℕ) (np : 1≤n) :
      S*R^n*dN n+D*R^(n+1)*dN (n+1)≤S*R*(dN n+dN (n+1)) := by
    have dn (n : ℕ) : 0≤dN n := integral_nonneg (fun _=>abs_nonneg _)
    have pow : R^n≤R := by simpa only [pow_one] using pow_le_pow_of_le_one R0 R1 np
    have w₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow Sp) (dn n)
    have w₂ := mul_le_mul_of_nonneg_right (mul_le_mul D1 pow (pow_nonneg R0 _) Sp) (dn (n+1))
    rw [pow_succ]
    nlinarith only [w₁,w₂]
  filter_upwards [time,ae_restrict_of_ae ZL.ae_differentiableWithinAt_of_mem_real] with t ta zd ht
  have hc := (zd (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have dl := (hc.hasDerivAt.fun_add (((hasDerivAt_id t).sub_const j.epoch).const_mul j.speed)).deriv
  simp only [mul_one,id_eq] at dl
  change deriv lab t=deriv Z t+j.speed at dl
  have drate : |deriv lab t-(m t+j.speed)|≤2*V := by
    rw [dl,add_sub_add_right_eq_sub]
    have zcap := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) ZL
    rw [Real.norm_eq_abs] at zcap
    exact (abs_sub _ _).trans (by linarith only [zcap,mcap t (Ioo_subset_Icc_self ht)])
  have h := raw t ht drate
  have eq := ta ht
  change deriv A t=_ at eq
  rw [eq]
  apply h.trans
  have j₁ := JP 1 (by decide)
  have j₂ := JP 2 (by decide)
  have j₄ := JP 4 (by decide)
  have v0 : 0≤V := j.L.coe_nonneg
  have dv (n : ℕ) : 0≤S*R*(dN n+dN (n+1)) :=
    mul_nonneg (mul_nonneg Sp R0) (add_nonneg (integral_nonneg (fun _=>abs_nonneg _))
      (integral_nonneg (fun _=>abs_nonneg _)))
  have g₂ := mul_le_mul_of_nonneg_right (show 1≤2*V by linarith only [v1]) (dv 2)
  have g₄ := mul_le_mul_of_nonneg_right (show 1≤2*V by linarith only [v1]) (dv 4)
  have g₁ := mul_le_mul_of_nonneg_left j₁ (show 0≤2*V by positivity)
  let J := fun n : ℕ=>S*R^n*dN n+D*R^(n+1)*dN (n+1)
  change J 4+J 2+2*V*J 1+B*R^2/2*Q t≤C₀*V*S*R+B*R^2/2*Q t
  dsimp only [C₀,J]
  norm_num at g₄ g₂ g₁ j₂ j₄ ⊢
  nlinarith only [g₄,g₂,g₁,j₂,j₄]


end KS.Stability
