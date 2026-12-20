import KS.Stability.DeepWings.ActualWingPlatformFields
import KS.Stability.DeepWings.FinitePlatformVariance

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Time-integrated true wing variance from the protected finite-foot
oscillation on a single moving wing. The representative platform is
selected from the actual envelope. Entrance storage, chord variance,
and the transport shell are charged by that same oscillation. -/
theorem PhysicalFiniteHeightLayer.wing_actual_moving_platform_variance {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d : ℝ} (ap : 0<j.a) (Jp : 0<j.L)
    (ab : a≤b) (cd : c≤d) (lo : j.a<a) (hi : b<j.b)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (buffer : ∀ x∈Ioo c d,∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (K : ℝ) (slope : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|)
    (ζ : ℝ × ℝ → ℝ) (ζC : Continuous ζ)
    (timeAC : ∀ x,AbsolutelyContinuousOnInterval (fun t => ζ (t,x)) a b)
    (space : ∀ t∈Icc a b,ContDiff ℝ 3 (fun x => ζ (t,x)))
    (edge : ∀ t∈Icc a b,∀ x∈({c,d} : Set ℝ),ζ (t,x)=0 ∧
      deriv (fun y => ζ (t,y)) x=0 ∧ deriv (deriv (fun y => ζ (t,y))) x=0)
    (ζpos : ∀ t∈Icc a b,∀ x∈Icc c d,0≤ζ (t,x))
    {M Z E W S S₁ S₃ : ℝ} (Mp : 0≤M) (Zp : 0≤Z) (Ep : 0≤E) (Sp : 0≤S)
    (left right anchor : ℝ→ℝ) (anchorM : Measurable anchor)
    (pad : ∀ t∈Icc a b,Icc (left t) (right t)⊆Icc c d)
    (within : ∀ t∈Icc a b,anchor t∈Icc (left t) (right t)) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let p := fun t => deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    let Zt := fun z : ℝ × ℝ => deriv (fun t => ζ (t,z.2)) z.1
    let Zx := fun z : ℝ × ℝ => deriv (fun x => ζ (z.1,x)) z.2
    let box := Icc a b ×ˢ Icc c d
    let D := 2*j.age*S*(M+j.L)
    BoundedMeasurableOnRect box Zt →
    BoundedMeasurableOnRect box Zx →
    (∀ᵐ t ∂volume.restrict (Ioc a b),∀ x∈Icc c d,|Zt (t,x)|≤Z*|Zx (t,x)|) →
    (∀ t∈Icc a b,(∫ x in c..d,ζ (t,x))≤W) →
    (∀ t∈Icc a b,(∫ x in c..d,|Zx (t,x)|)≤S₁) →
    (∀ t∈Icc a b,(∫ x in c..d,|deriv (deriv (deriv (fun y => ζ (t,y)))) x|)≤S₃) →
    (∀ t∈Icc a b,∀ x∈Icc c d,|U t x|≤M) →
    (∀ t∈Icc a b,∀ x∈Icc c d,ζ (t,x)≠0 ∨ Zx (t,x)≠0 →
      ∀ y,|y-x|≤4*j.age*(j.L:ℝ) → y∈Icc (left t) (right t)) →
    (∀ t∈Icc a b,∀ x∈Icc (left t) (right t),|p t x-p t (anchor t)|≤S) →
    (∀ t∈Icc a b,∀ x∈Icc c d,ζ (t,x)≠0 → |j.ownFootError (t,x)|≤E) →
    ∃ m : ℝ→ℝ,Measurable m ∧ (∀ t∈Icc a b,m t=p t (anchor t)) ∧
      (∫ t in a..b,∫ x in c..d,ζ (t,x)*(U t x-m t)^2)≤
        4*(D*W)+(b-a)*(4*((M+j.L)*(S₁+S₃)+(E+S^2/2)*W+D*(Z+j.L)*S₁)+2*S^2*W) := by
  intro H U p Zt Zx box D bt bx move width sx sxxx cap coverage oscillate foot
  let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
  obtain ⟨bf,_,bp,_⟩ := j.wing_rectangle_fields ap lo hi room K slope
  obtain ⟨P,PM,PE,_,_,_⟩ := bp
  let m := fun t=>P (t,anchor t)
  have mm : Measurable m := PM.comp (measurable_id.prodMk anchorM)
  have em (t : ℝ) (ht : t∈Icc a b) : m t=p t (anchor t) := by
    exact PE (show (t,anchor t)∈box from ⟨ht,pad t ht (within t ht)⟩)
  have tt (t : ℝ) (ht : t∈Icc a b) : t∈Ioo j.a j.b := ⟨lo.trans_le ht.1,ht.2.trans_lt hi⟩
  have pm (t : ℝ) (ht : t∈Icc a b) : |m t|≤j.L := by
    have H := reverse_joint_local_envelope_derivative (H t) (U t) j.huv j.hAge Jp
      (j.spaceLip t (Ioo_subset_Icc_self (tt t ht)))
      (fun x _=>hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t x (ap.trans (tt t ht).1))
      (slope t (tt t ht)) (room (pad t ht (within t ht)))
    have hh := H.2.2.1
    change |anchor t+j.age*p t (anchor t)-anchor t|≤j.age*(j.L:ℝ) at hh
    rw [add_sub_cancel_left,abs_mul,abs_of_pos j.hAge] at hh
    rw [em t ht]
    exact le_of_mul_le_mul_left hh j.hAge
  have fields (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈Icc c d)
      (act : ζ (t,x)≠0 ∨ Zx (t,x)≠0) :
      |p t x|≤j.L ∧ f (t,x)≤D ∧
      finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,x)≤S^2/2 := by
    have vv := j.wing_platform_fields_from_oscillation (m:=m t) (S:=S) (x:=x) (M:=M) ap (tt t ht) Jp Mp
      ((pad t ht).trans room) (coverage t ht x hx act) (within t ht) (slope t (tt t ht))
      (fun y hy=>by rw [em t ht]; exact oscillate t ht y hy)
      (fun y hy=>cap t ht y (pad t ht hy))
    exact ⟨vv.2.2.1,vv.2.2.2.2,vv.2.2.2.1⟩
  have Dp : 0≤D := by dsimp only [D]; have hd := j.hAge; positivity
  have MpL : 0≤M+(j.L:ℝ) := add_nonneg Mp j.L.coe_nonneg
  have pmL (t : ℝ) (ht : t∈Icc a b) : |m t|≤M+(j.L:ℝ) :=
    (pm t ht).trans (le_add_of_nonneg_left Mp)
  have capL (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈Icc c d) :
      |U t x|≤M+(j.L:ℝ) := (cap t ht x hx).trans (le_add_of_nonneg_right j.L.coe_nonneg)
  have Gp : 0≤S^2/2 := div_nonneg (sq_nonneg S) (by norm_num)
  have control := j.wing_platform_variance (M:=M+j.L) (N:=(j.L:ℝ)) (G:=S^2/2)
    (W:=W) (S₁:=S₁) (S₃:=S₃) (S:=S) ap Jp ab cd lo hi room buffer K slope ζ ζC
    timeAC space edge ζpos MpL j.L.coe_nonneg Zp Ep Gp Dp
    m mm pmL Sp bt bx move width sx sxxx capL
    (fun t ht x hx act=>⟨(fields t ht x hx (Or.inr act)).1,(fields t ht x hx (Or.inr act)).2.1⟩)
    (fun t ht x hx act=>⟨foot t ht x hx act,(fields t ht x hx (Or.inl act)).2.2⟩)
    (fun t ht x hx act=>by
      have hh := coverage t ht x hx (Or.inl act) x (by simp; have hp := j.hAge; positivity)
      rw [em t ht]; exact oscillate t ht x hh)
  have init : (∫ x in c..d,f (a,x)*ζ (a,x))≤D*W := by
    have zs : Continuous (fun x : ℝ => ζ (a,x)) := ζC.comp (continuous_const.prodMk continuous_id)
    have ht : a∈Icc a b := ⟨le_rfl,ab⟩
    have bfI : IntervalIntegrable (fun x=>f (a,x)*ζ (a,x)) volume c d := by
      exact (bf.mul (BoundedMeasurableOnRect.continuousOn (S:=box)
        (isCompact_Icc.prod isCompact_Icc) ζC)).intervalIntegrable_slice cd (fun x hx=>⟨ht,hx⟩)
    calc
      _ ≤ ∫ x in c..d,D*ζ (a,x) := by
        apply intervalIntegral.integral_mono_on cd bfI ((zs.const_mul D).intervalIntegrable c d)
        intro x hx
        by_cases act : ζ (a,x)=0
        · simp only [act,mul_zero,le_rfl]
        · exact mul_le_mul_of_nonneg_right (fields a ht x hx (Or.inl act)).2.1 (ζpos a ht x hx)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (width a ht) Dp
  refine ⟨m,mm,em,?_⟩
  exact control.trans (add_le_add (mul_le_mul_of_nonneg_left init (show (0:ℝ)≤4 by norm_num)) le_rfl)

end KS.Stability
