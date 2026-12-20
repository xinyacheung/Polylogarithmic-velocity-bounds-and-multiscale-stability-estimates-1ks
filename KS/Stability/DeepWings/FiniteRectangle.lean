import KS.Stability.DeepWings.FiniteTimeTrace
import KS.Stability.DeepWings.FiniteSpatialWeak
import KS.Stability.Estimates.GapRectangleFields
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Finite-envelope version of the true two-ended material estimate.
The cutoff may be only absolutely continuous in time. Its measurable
derivative is used on the same closed physical window. -/
theorem PhysicalFiniteHeightLayer.wing_weak_rectangle {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d : ℝ} (ap : 0<j.a) (Lp : 0<j.L)
    (ab : a≤b) (cd : c≤d) (lo : j.a<a) (hi : b<j.b)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (buffer : ∀ x∈Ioo c d,∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (K : ℝ) (slope : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|)
    (ζ : ℝ × ℝ → ℝ) (C : Continuous ζ)
    (timeAC : ∀ x,AbsolutelyContinuousOnInterval (fun t => ζ (t,x)) a b)
    (space : ∀ t∈Icc a b,ContDiff ℝ 1 (fun x => ζ (t,x)))
    (side : ∀ t∈Icc a b,ζ (t,c)=0 ∧ ζ (t,d)=0) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let e := fun t x => physicalKSHeightLinearTerm φ hφ t (x+j.speed*(t-j.epoch))
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let p := fun t => deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
    let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
    let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
    let e_c := fun z : ℝ × ℝ => (1-w z)*e z.1 (l z)+w z*e z.1 (r z)
    let J := fun z : ℝ × ℝ => e z.1 z.2-e_c z+finiteClippedEnvelopeGeometry H j.hab j.huv j.age z
    let Dₓ := fun t x => deriv (fun y => f (t,y)) x
    let Zt := fun z : ℝ × ℝ => deriv (fun t => ζ (t,z.2)) z.1
    let Zx := fun z : ℝ × ℝ => deriv (fun x => ζ (z.1,x)) z.2
    let box := Icc a b ×ˢ Icc c d
    BoundedMeasurableOnRect box f →
    BoundedMeasurableOnRect box J →
    BoundedMeasurableOnRect box (Function.uncurry p) →
    BoundedMeasurableOnRect box (Function.uncurry Dₓ) →
    BoundedMeasurableOnRect box Zt →
    BoundedMeasurableOnRect box Zx →
    (∫ x in c..d,f (b,x)*ζ (b,x)-f (a,x)*ζ (a,x))+
      (∫ t in a..b,∫ x in c..d,ζ (t,x)*((Dₓ t x)^2/2)) =
      ∫ t in a..b,∫ x in c..d,ζ (t,x)*J (t,x)+f (t,x)*(Zt (t,x)+p t x*Zx (t,x)-ζ (t,x)/j.age) := by
  intro H e f p l r w ec J Dx Zt Zx box bf bj bp bx bt bZx
  have B : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have bz := BoundedMeasurableOnRect.continuousOn B C
  have bs : BoundedMeasurableOnRect box (fun z => (Dx z.1 z.2)^2/2) :=
    ((bx.mul bx).mul (BoundedMeasurableOnRect.const (1/2))).congr (by intro z _; dsimp only [Function.uncurry_def]; ring)
  let time := fun z : ℝ × ℝ => f z*Zt z
  let src := fun z : ℝ × ℝ => (J z-(Dx z.1 z.2)^2/2-p z.1 z.2*Dx z.1 z.2)*ζ z
  let adv := fun z : ℝ × ℝ => Dx z.1 z.2*(p z.1 z.2*ζ z)
  let endtrace := fun x : ℝ => f (b,x)*ζ (b,x)-f (a,x)*ζ (a,x)
  let geo := fun z : ℝ × ℝ => f z*(p z.1 z.2*Zx z-ζ z/j.age)
  have biTime : BoundedMeasurableOnRect box time := bf.mul bt
  have biSrc : BoundedMeasurableOnRect box src := ((bj.sub bs).sub (bp.mul bx)).mul bz
  have biAdv : BoundedMeasurableOnRect box adv := bx.mul (bp.mul bz)
  have div : BoundedMeasurableOnRect box (fun z => ζ z/j.age) :=
    (bz.mul (BoundedMeasurableOnRect.const (j.age⁻¹))).congr (fun z _ => (div_eq_mul_inv _ _).symm)
  have biGeo : BoundedMeasurableOnRect box geo := bf.mul ((bp.mul bZx).sub div)
  have sub : uIoc a b ×ˢ uIoc c d⊆box := by
    rw [uIoc_of_le ab,uIoc_of_le cd]
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have swap (F : ℝ × ℝ → ℝ) (hF : BoundedMeasurableOnRect box F) :
      (∫ t in a..b,∫ x in c..d,F (t,x))=∫ x in c..d,∫ t in a..b,F (t,x) :=
    intervalIntegral_intervalIntegral_swap (F:=fun t x => F (t,x))
      ((hF.integrableOn B).mono_set sub)
  have contGap : Continuous f :=
    (finiteClippedEnvelopeRays_measurable H j.hab j.huv j.hAge j.timeLip j.spaceLip).1
  have eI : IntervalIntegrable endtrace volume c d := by
    have sa : Continuous (fun x : ℝ => (a,x)) := continuous_const.prodMk continuous_id
    have sb : Continuous (fun x : ℝ => (b,x)) := continuous_const.prodMk continuous_id
    exact (((contGap.comp sb).mul (C.comp sb)).sub ((contGap.comp sa).mul (C.comp sa))).intervalIntegrable c d
  have srcI : IntervalIntegrable (fun x => ∫ t in a..b,src (t,x)) volume c d := by
    have I : Integrable src ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := by
      rw [Measure.prod_restrict,←Measure.volume_eq_prod]
      exact (biSrc.integrableOn B).mono_set sub
    rw [intervalIntegrable_iff]
    change Integrable (fun x => ∫ t in a..b,src (t,x)) (volume.restrict (uIoc c d))
    simpa only [intervalIntegral.integral_of_le ab,uIoc_of_le ab] using I.integral_prod_right
  have tb : (∫ t in a..b,∫ x in c..d,time (t,x))=
      (∫ x in c..d,endtrace x)-(∫ t in a..b,∫ x in c..d,src (t,x)) := by
    rw [swap time biTime,swap src biSrc,←intervalIntegral.integral_sub eI srcI]
    apply intervalIntegral.integral_congr_ae
    have endpt : ∀ᵐ x : ℝ,x≠d := by
      apply ae_iff.mpr
      classical
      simpa only [not_not,ofPred_eq_eq_singleton] using measure_singleton (μ:=(volume : Measure ℝ)) d
    filter_upwards [j.wing_time_trace ap Lp ab lo hi (Ioo_subset_Icc_self.trans room) buffer K slope,endpt] with x hx hd hm
    rw [uIoc_of_le cd] at hm
    exact (hx ⟨hm.1,lt_of_le_of_ne hm.2 hd⟩ (fun t => ζ (t,x)) (timeAC x)).2
  have sb : (∫ t in a..b,∫ x in c..d,adv (t,x))=-(∫ t in a..b,∫ x in c..d,geo (t,x)) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ab]
    intro t ht
    have Ti : t∈Ioo j.a j.b := ⟨lo.trans_le ht.1,ht.2.trans_lt hi⟩
    have TT : t∈Icc j.a j.b := Ioo_subset_Icc_self Ti
    have Ux (x : ℝ) (_ : x∈Ioo j.u j.v) := hasDerivAt_physicalKSGalileanHeight_space φ hφ
      j.speed j.epoch t x (ap.trans Ti.1)
    have S := finiteTwoFoot_wing_weak_spatial j.huv j.hAge j.L.coe_nonneg cd room
      (j.spaceLip t TT) Ux (slope t Ti) (fun x => ζ (t,x)) (space t ht) (side t ht).1 (side t ht).2
    have same (x : ℝ) (hx : x∈Icc c d) :
        HasDerivAt (fun y => f (t,y)) (deriv (fun y => H t y-twoFootEnvelopeIn (H t) j.age j.u j.v y) x) x := by
      have h := (finiteTwoFoot_wing_transport j.huv j.hAge j.L.coe_nonneg (j.spaceLip t TT)
        Ux (slope t Ti) x (room hx)).2.1
      apply ((h.congr_deriv h.deriv.symm)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (room hx).1 (room hx).2] with z hz
      exact finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg TT
        (Ioo_subset_Icc_self hz) (j.spaceLip t TT)
    have eq1 : (∫ x in c..d,adv (t,x))=
        ∫ x in c..d,deriv (fun y => H t y-twoFootEnvelopeIn (H t) j.age j.u j.v y) x*(p t x*ζ (t,x)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le cd]
      intro x hx
      exact congrArg (fun y => y*(p t x*ζ (t,x))) (same x hx).deriv
    have eq2 : (∫ x in c..d,geo (t,x))=
        ∫ x in c..d,(H t x-twoFootEnvelopeIn (H t) j.age j.u j.v x)*(p t x*Zx (t,x)-ζ (t,x)/j.age) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le cd]
      intro x hx
      exact congrArg (fun y => y*(p t x*Zx (t,x)-ζ (t,x)/j.age))
        (finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg TT
          (Ioo_subset_Icc_self (room hx)) (j.spaceLip t TT))
    change (∫ x in c..d,adv (t,x))=-(∫ x in c..d,geo (t,x))
    rw [eq1,eq2]
    exact S
  let D := fun z : ℝ × ℝ => ζ z*((Dx z.1 z.2)^2/2)
  let Q := fun z : ℝ × ℝ => ζ z*J z
  let E := fun g : ℝ × ℝ → ℝ => ∫ t in a..b,∫ x in c..d,g (t,x)
  have hD : BoundedMeasurableOnRect box D := bz.mul bs
  have hQ : BoundedMeasurableOnRect box Q := bz.mul bj
  have addE (v w : ℝ × ℝ → ℝ) (hv : BoundedMeasurableOnRect box v) (hw : BoundedMeasurableOnRect box w) :
      E (fun z => v z+w z)=E v+E w := by
    have i (u : ℝ × ℝ → ℝ) (hu : BoundedMeasurableOnRect box u) :
        IntervalIntegrable (fun t => ∫ x in c..d,u (t,x)) volume a b := by
      have I : Integrable u ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := by
        rw [Measure.prod_restrict,←Measure.volume_eq_prod]
        exact (hu.integrableOn B).mono_set sub
      rw [intervalIntegrable_iff]
      change Integrable (fun t => ∫ x in c..d,u (t,x)) (volume.restrict (uIoc a b))
      simpa only [intervalIntegral.integral_of_le cd,uIoc_of_le cd] using I.integral_prod_left
    change (∫ t in a..b,∫ x in c..d,v (t,x)+w (t,x))=_
    rw [←intervalIntegral.integral_add (i v hv) (i w hw)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ab]
    intro t ht
    exact intervalIntegral.integral_add
      (hv.intervalIntegrable_slice cd (fun _ hx => ⟨ht,hx⟩))
      (hw.intervalIntegrable_slice cd (fun _ hx => ⟨ht,hx⟩))
  have hs : E (fun z => src z+(D z+adv z))=E Q := by
    have Qe : (fun z : ℝ × ℝ => src z+(D z+adv z))=Q := by
      funext z
      dsimp only [src,D,adv,Q]
      ring
    exact congrArg E Qe
  rw [addE src _ biSrc (hD.add biAdv),addE D adv hD biAdv] at hs
  have htpost : E (fun z => Q z+(time z+geo z))=E Q+(E time+E geo) := by
    rw [addE Q _ hQ (biTime.add biGeo),addE time geo biTime biGeo]
  have finish : (∫ x in c..d,endtrace x)+E D=E (fun z => Q z+(time z+geo z)) := by
    change E time=(∫ x in c..d,endtrace x)-E src at tb
    change E adv= -E geo at sb
    rw [htpost]
    linarith only [tb,sb,hs]
  let rhs := fun z : ℝ × ℝ => ζ z*J z+f z*(Zt z+p z.1 z.2*Zx z-ζ z/j.age)
  change (∫ x in c..d,endtrace x)+E D=E rhs
  have final : (fun z : ℝ × ℝ => Q z+(time z+geo z))=rhs := by
    funext z
    dsimp only [Q,time,geo,rhs]
    ring
  exact finish.trans (congrArg E final)

end KS.Stability
