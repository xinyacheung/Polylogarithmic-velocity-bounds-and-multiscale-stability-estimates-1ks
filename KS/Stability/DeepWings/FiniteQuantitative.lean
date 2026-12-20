import KS.Stability.DeepWings.FiniteRectangleFields
import KS.Stability.DeepWings.ActualGalileanSpatialCost
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- 6226 W2 on an actual finite protected wing in its own straight
frame. It retains the true endpoint storage and uses quantitative
bounds only on the occupied cutoff region. -/
theorem PhysicalFiniteHeightLayer.wing_quantitative {φ : H1} {hφ}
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
    (Zp : 0≤Z) (Ep : 0≤E) (Gp : 0≤G) (Dp : 0≤D) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let p := fun t => deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    let _e := fun t x => j.ownLinearError (t,x)
    let _J := fun z : ℝ × ℝ => j.ownLinearError z-j.ownFootError z+
      finiteClippedEnvelopeGeometry H j.hab j.huv j.age z
    let Dx := fun t x => deriv (fun y => f (t,y)) x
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
    (∫ x in c..d,f (b,x)*ζ (b,x)-f (a,x)*ζ (a,x))+
      (∫ t in a..b,∫ x in c..d,ζ (t,x)*((Dx t x)^2/2)) ≤
      (b-a)*(M*(S₁+S₃)+(E+G)*W+D*(Z+N)*S₁) := by
  intro H U f p e J Dx Zt Zx box bt bx move width sx sxxx cap support foot
  obtain ⟨bf,bJ,bp,bd⟩ := j.wing_rectangle_fields ap lo hi room K slope
  let F := fun z : ℝ × ℝ => ζ z*J z+f z*(Zt z+p z.1 z.2*Zx z-ζ z/j.age)
  let A := fun z : ℝ × ℝ => ζ z*e z.1 z.2
  let G₀ := fun z : ℝ × ℝ =>
    ζ z*(-j.ownFootError z+finiteClippedEnvelopeGeometry H j.hab j.huv j.age z)+
      f z*(Zt z+p z.1 z.2*Zx z-ζ z/j.age)
  have f_eq (t x : ℝ) : F (t,x)=A (t,x)+G₀ (t,x) := by dsimp only [F,A,G₀,J,e]; ring
  have B : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have be : BoundedMeasurableOnRect box (Function.uncurry e) := by
    obtain ⟨s,sm,eq,S,sp,price⟩ := j.ownLinearError_bounded_on_rect c d ap
    have sub : box⊆Icc j.a j.b ×ˢ Icc c d :=
      fun z hz => ⟨⟨lo.le.trans hz.1.1,hz.1.2.trans hi.le⟩,hz.2⟩
    exact ⟨s,sm,fun z hz => eq (sub hz),S,sp,fun z hz => price z (sub hz)⟩
  have bζ := BoundedMeasurableOnRect.continuousOn (S:=box) B C
  have bA : BoundedMeasurableOnRect box A := bζ.mul be
  have bh : BoundedMeasurableOnRect box (fun z => ζ z/j.age) :=
    (bζ.mul (BoundedMeasurableOnRect.const j.age⁻¹)).congr (fun z _ => (div_eq_mul_inv _ _).symm)
  have bF : BoundedMeasurableOnRect box F := (bζ.mul bJ).add (bf.mul ((bt.add (bp.mul bx)).sub bh))
  have bG₀ : BoundedMeasurableOnRect box G₀ :=
    (bF.sub bA).congr (by rintro ⟨t,x⟩ _; change F (t,x)-A (t,x)=G₀ (t,x); rw [f_eq,add_sub_cancel_left])
  have weak := j.wing_weak_rectangle ap Jp ab cd lo hi room buffer K slope ζ C timeAC
    (fun t ht => (space t ht).of_le (by norm_num))
    (fun t ht => ⟨(edge t ht c (by simp)).1,(edge t ht d (by simp)).1⟩) bf bJ bp bd bt bx
  rw [weak]
  change (∫ t in a..b,∫ x in c..d,F (t,x))≤_
  have integrable : IntervalIntegrable (fun t => ∫ x in c..d,F (t,x)) volume a b := by
    have I := bF.integrable_on_restricted_product B
      (show Ioc a b ×ˢ Ioc c d⊆box from Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
      (by simpa only [IntegrableOn,intervalIntegral.integral_of_le cd] using I.integral_prod_left)
  let Λ := M*(S₁+S₃)+(E+G)*W+D*(Z+N)*S₁
  calc
    _ ≤ ∫ _ in a..b,Λ := by
      rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
      apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp integrable) (integrable_const Λ)
      filter_upwards [move,ae_restrict_mem measurableSet_Ioc] with t mv ht₀
      have ht : t∈Icc a b := Ioc_subset_Icc_self ht₀
      have here (x : ℝ) (hx : x∈Icc c d) : (t,x)∈box := ⟨ht,hx⟩
      simp only [f_eq]
      rw [intervalIntegral.integral_add (bA.intervalIntegrable_slice cd here) (bG₀.intervalIntegrable_slice cd here)]
      have lin := actual_deep_wing_galilean_linear_flux_abs_le φ hφ
        (ap.trans (lo.trans_le ht.1)) cd (fun x => ζ (t,x)) (space t ht) (edge t ht) (cap t ht)
      have dzc : Continuous (fun x => Zx (t,x)) := (space t ht).continuous_deriv (by norm_num)
      have zc : Continuous (fun x => ζ (t,x)) := C.comp (continuous_const.prodMk continuous_id)
      have C3 : Continuous (fun x => deriv (deriv (deriv (fun y => ζ (t,y)))) x) :=
        (show ContDiff ℝ 0 _ from (space t ht).deriv'.deriv'.deriv').continuous
      have H₁ : (∫ x in c..d,A (t,x))≤M*(S₁+S₃) := by
        refine (le_abs_self _).trans (lin.trans (mul_le_mul_of_nonneg_left ?_ Mp))
        change (∫ x in c..d,|Zx (t,x)|+|deriv (deriv (deriv (fun y => ζ (t,y)))) x|)≤_
        rw [intervalIntegral.integral_add (dzc.abs.intervalIntegrable c d) (C3.abs.intervalIntegrable c d)]
        exact add_le_add (sx t ht) (sxxx t ht)
      have Q (x : ℝ) (hx : x∈Icc c d) :
          G₀ (t,x)≤(E+G)*ζ (t,x)+D*(Z+N)*|Zx (t,x)| := by
        have zpos := ζpos t ht x hx
        have fpos : 0≤f (t,x) := (twoFootEnvelope_gap_bound j.hAge
          (clipped_height_lipschitz j.huv j.L.coe_nonneg
            (j.spaceLip _ (projIcc j.a j.b j.hab t).property)) x).1
        have first : ζ (t,x)*(-j.ownFootError (t,x)+finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,x))
            ≤(E+G)*ζ (t,x) := by
          by_cases z : ζ (t,x)=0
          · rw [z,mul_zero,zero_mul]
          · rw [mul_comm (ζ (t,x))]
            exact mul_le_mul_of_nonneg_right
              (add_le_add ((neg_le_abs _).trans (foot t ht x hx z).1) (foot t ht x hx z).2) zpos
        have next : f (t,x)*(Zt (t,x)+p t x*Zx (t,x))≤D*(Z+N)*|Zx (t,x)| := by
          by_cases z : Zx (t,x)=0
          · have t0 : Zt (t,x)=0 := abs_eq_zero.mp (le_antisymm
              (by simpa only [z,abs_zero,mul_zero] using mv x hx) (abs_nonneg _))
            simp only [z,t0,mul_zero,zero_add,abs_zero,le_refl]
          · obtain ⟨p0,d0⟩ := support t ht x hx z
            have v := le_abs_self (Zt (t,x))
            have v' := le_abs_self (p t x*Zx (t,x))
            rw [abs_mul] at v'
            have top := add_le_add (v.trans (mv x hx))
              (v'.trans (mul_le_mul_of_nonneg_right p0 (abs_nonneg _)))
            rw [←add_mul] at top
            exact (mul_le_mul_of_nonneg_left top fpos).trans (by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right d0 (by positivity))
        dsimp only [G₀]
        linarith only [first,next,mul_nonneg fpos (div_nonneg zpos j.hAge.le),
          show f (t,x)*((Zt (t,x)+p t x*Zx (t,x))-ζ (t,x)/j.age)=
            f (t,x)*(Zt (t,x)+p t x*Zx (t,x))-f (t,x)*(ζ (t,x)/j.age) by ring]
      have I₁ := (zc.intervalIntegrable (μ:=volume) c d).const_mul (E+G)
      have I₂ := (dzc.abs.intervalIntegrable (μ:=volume) c d).const_mul (D*(Z+N))
      have H₂ := intervalIntegral.integral_mono_on (μ:=volume) cd
        (bG₀.intervalIntegrable_slice cd here) (I₁.add I₂) Q
      simp only [intervalIntegral.integral_add I₁ I₂,intervalIntegral.integral_const_mul] at H₂
      have H₃ : (∫ x in c..d,G₀ (t,x))≤(E+G)*W+D*(Z+N)*S₁ :=
        H₂.trans (add_le_add (mul_le_mul_of_nonneg_left (width t ht) (add_nonneg Ep Gp))
          (mul_le_mul_of_nonneg_left (sx t ht) (mul_nonneg Dp (add_nonneg Zp Np))))
      change _≤Λ
      dsimp only [Λ]
      linarith only [H₁,H₃]
    _ = _ := by simp only [intervalIntegral.integral_const,smul_eq_mul,Λ]

end KS.Stability
