import KS.Stability.DeepWings.FiniteQuantitative
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- True finite-wing variance about any measured platform. The height storage is paid only once at entrance. -/
theorem PhysicalFiniteHeightLayer.wing_platform_variance {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d : ℝ} (ap : 0<j.a) (Jp : 0<j.L)
    (ab : a≤b) (cd : c≤d) (lo : j.a<a) (hi : b<j.b)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (buffer : ∀ x∈Ioo c d,∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (K : ℝ) (slope : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|)
    (ζ : ℝ × ℝ → ℝ) (C : Continuous ζ)
    (timeAC : ∀ x,AbsolutelyContinuousOnInterval (fun t => ζ (t,x)) a b)
    (space : ∀ t∈Icc a b,ContDiff ℝ 3 (fun x => ζ (t,x)))
    (edge : ∀ t∈Icc a b,∀ x∈({c,d} : Set ℝ),ζ (t,x)=0 ∧
      deriv (fun y => ζ (t,y)) x=0 ∧ deriv (deriv (fun y => ζ (t,y))) x=0)
    (ζpos : ∀ t∈Icc a b,∀ x∈Icc c d,0≤ζ (t,x))
    {M N Z E G D W S₁ S₃ : ℝ} (Mp : 0≤M) (Np : 0≤N)
    (Zp : 0≤Z) (Ep : 0≤E) (Gp : 0≤G) (Dp : 0≤D)
    (m : ℝ → ℝ) (mm : Measurable m) (mcap : ∀ t∈Icc a b,|m t|≤M) {S : ℝ} (Sp : 0≤S) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let p := fun t => deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    let _e := fun t x => j.ownLinearError (t,x)
    let _J := fun z : ℝ × ℝ => j.ownLinearError z-j.ownFootError z+
      finiteClippedEnvelopeGeometry H j.hab j.huv j.age z
    let _Dx := fun t x => deriv (fun y => f (t,y)) x
    let Zt := fun z : ℝ × ℝ => deriv (fun t => ζ (t,z.2)) z.1
    let Zx := fun z : ℝ × ℝ => deriv (fun x => ζ (z.1,x)) z.2
    let box := Icc a b ×ˢ Icc c d
    BoundedMeasurableOnRect box Zt →
    BoundedMeasurableOnRect box Zx →
    (∀ᵐ t ∂volume.restrict (Ioc a b),∀ x∈Icc c d,|Zt (t,x)|≤Z*|Zx (t,x)|) →
    (∀ t∈Icc a b,(∫ x in c..d,ζ (t,x))≤W) →
    (∀ t∈Icc a b,(∫ x in c..d,|Zx (t,x)|)≤S₁) →
    (∀ t∈Icc a b,(∫ x in c..d,|deriv (deriv (deriv (fun y => ζ (t,y)))) x|)≤S₃) →
    (∀ t∈Icc a b,∀ x∈Icc c d,|U t x|≤M) →
    (∀ t∈Icc a b,∀ x∈Icc c d,Zx (t,x)≠0 → |p t x|≤N ∧ f (t,x)≤D) →
    (∀ t∈Icc a b,∀ x∈Icc c d,ζ (t,x)≠0 →
      |j.ownFootError (t,x)|≤E ∧ finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,x)≤G) →

    (∀ t∈Icc a b,∀ x∈Icc c d,ζ (t,x)≠0 → |p t x-m t|≤S) →
    (∫ t in a..b,∫ x in c..d,ζ (t,x)*(U t x-m t)^2) ≤
      4*(∫ x in c..d,f (a,x)*ζ (a,x))+
        (b-a)*(4*(M*(S₁+S₃)+(E+G)*W+D*(Z+N)*S₁)+2*S^2*W) := by
  intro H U f p e J Dx Zt Zx box bt bx move width sx sxxx cap support foot mean
  have pay := j.wing_quantitative ap Jp ab cd lo hi room buffer K slope ζ C timeAC space edge ζpos
    Mp Np Zp Ep Gp Dp bt bx move width sx sxxx cap support foot
  obtain ⟨bf,_,bp,bd⟩ := j.wing_rectangle_fields ap lo hi room K slope
  let A := fun z : ℝ×ℝ => ζ z*(U z.1 z.2-m z.1)^2
  let Q := fun z : ℝ×ℝ => ζ z*((Dx z.1 z.2)^2/2)
  have qc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have wB := BoundedMeasurableOnRect.continuousOn (S:=box) qc C
  have qB : BoundedMeasurableOnRect box Q := wB.mul (((bd.mul bd).mul
    (BoundedMeasurableOnRect.const (1/2))).congr (by intro z _; dsimp only [Function.uncurry_def]; ring))
  have sub : box⊆Icc j.a j.b ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨⟨lo.le.trans hz.1.1,hz.1.2.trans hi.le⟩,mem_univ _⟩
  have uc : ContinuousOn (Function.uncurry U) box := (j.ownVelocity_continuousOn ap).mono sub
  have uB : BoundedMeasurableOnRect box (Function.uncurry U) :=
    BoundedMeasurableOnRect.of_continuousOn_compact qc uc
  have mB : BoundedMeasurableOnRect box (fun z=>m z.1) :=
    ⟨_,mm.comp measurable_fst,fun _ _=>rfl,M,Mp,fun z hz=>mcap _ hz.1⟩
  have A₂ : BoundedMeasurableOnRect box A :=
    wB.mul (((uB.sub mB).mul (uB.sub mB)).congr (by intro z _; simp only [pow_two,Function.uncurry_def]))
  have localid (t x : ℝ) (ht : t∈Icc a b) (hx : x∈Icc c d) :
      Dx t x=U t x-p t x := by
    have ti := (sub (show (t,x)∈box from ⟨ht,hx⟩)).1
    have tt : t∈Ioo j.a j.b := ⟨lo.trans_le ht.1,ht.2.trans_lt hi⟩
    have z := (finiteTwoFoot_wing_transport j.huv j.hAge j.L.coe_nonneg (j.spaceLip t ti)
      (fun x _ => hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t x (ap.trans tt.1))
      (slope t tt) x (room hx)).2.1
    have id : HasDerivAt (fun y=>f (t,y)) (U t x-p t x) x := by
      apply z.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (room hx).1 (room hx).2] with y hy
      exact finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg ti
        (Ioo_subset_Icc_self hy) (j.spaceLip t ti)
    exact id.deriv
  have integrable (D : ℝ×ℝ→ℝ) (hD : BoundedMeasurableOnRect box D) :
      IntervalIntegrable (fun t=>∫ x in c..d,D (t,x)) volume a b := by
    have I := hD.integrable_on_restricted_product qc
      (show Ioc a b ×ˢ Ioc c d⊆box from Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
      (by simpa only [IntegrableOn,intervalIntegral.integral_of_le cd] using I.integral_prod_left)
  have out : (∫ t in a..b,∫ x in c..d,A (t,x)) ≤
      (∫ t in a..b,4*(∫ x in c..d,Q (t,x))+2*S^2*W) := by
    apply intervalIntegral.integral_mono_on ab (integrable A A₂)
      (((integrable Q qB).const_mul 4).add intervalIntegrable_const)
    intro t ht
    have here (x : ℝ) (hx : x∈Icc c d) : (t,x)∈box := ⟨ht,hx⟩
    have H (x : ℝ) (hx : x∈Icc c d) :
        A (t,x)≤4*Q (t,x)+(2*S^2)*ζ (t,x) := by
      by_cases ze : ζ (t,x)=0
      · simp [A,Q,ze]
      · have val := sq_le_sq.mpr ((mean t ht x hx ze).trans_eq (abs_of_nonneg Sp).symm)
        have e := localid t x ht hx
        have d : (U t x-m t)^2≤2*(Dx t x)^2+2*S^2 := by
          rw [e]
          nlinarith only [val,sq_nonneg ((U t x-p t x)-(p t x-m t))]
        have b := mul_le_mul_of_nonneg_left d (ζpos t ht x hx)
        dsimp only [A,Q]
        nlinarith only [b]
    refine (intervalIntegral.integral_mono_on cd (A₂.intervalIntegrable_slice cd here)
      (((qB.intervalIntegrable_slice cd here).const_mul 4).add ((wB.intervalIntegrable_slice cd here).const_mul _)) H).trans ?_
    rw [intervalIntegral.integral_add ((qB.intervalIntegrable_slice cd here).const_mul 4)
      ((wB.intervalIntegrable_slice cd here).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    have H := mul_le_mul_of_nonneg_left (width t ht) (show 0≤2*S^2 by positivity)
    linarith only [H]
  rw [intervalIntegral.integral_add ((integrable Q qB).const_mul 4) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at out
  have exit : 0≤∫ x in c..d,f (b,x)*ζ (b,x) := intervalIntegral.integral_nonneg cd
    (fun x hx=>mul_nonneg (twoFootEnvelope_gap_bound j.hAge
      (clipped_height_lipschitz j.huv j.L.coe_nonneg (j.spaceLip _ (projIcc j.a j.b j.hab b).property)) x).1
      (ζpos b ⟨ab,le_rfl⟩ x hx))
  change (∫ t in a..b,∫ x in c..d,A (t,x))≤_
  change (∫ x in c..d,f (b,x)*ζ (b,x)-f (a,x)*ζ (a,x))+
    (∫ t in a..b,∫ x in c..d,ζ (t,x)*(Dx t x^2/2)) ≤
      (b-a)*(M*(S₁+S₃)+(E+G)*W+D*(Z+N)*S₁) at pay
  have fζ := bf.mul wB
  rw [intervalIntegral.integral_sub
    (fζ.intervalIntegrable_slice cd (fun x hx=>⟨⟨ab,le_rfl⟩,hx⟩))
    (fζ.intervalIntegrable_slice cd (fun x hx=>⟨⟨le_rfl,ab⟩,hx⟩))] at pay
  dsimp only [Q] at out
  linarith only [pay,out,exit]


end KS.Stability
