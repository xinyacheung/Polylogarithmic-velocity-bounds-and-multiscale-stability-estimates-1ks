import KS.Stability.DeepWings.ActualMovingAsymmetricTest
import KS.Stability.DeepWings.ActualMovingPlatformVariance
import KS.Stability.DeepWings.ActualShortContactError

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Apply the true finite-wing W2 balance with the actual asymmetric
test transported by a fixed marker. All linear cutoff costs are
derived from that test, including the short inner cutoff's third jet. -/
theorem PhysicalFiniteHeightLayer.wing_actual_asymmetric_variance {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d ρ W s M S K E : ℝ}
    (ap : 0<j.a) (Jp : 0<j.L) (ab : a≤b) (cd : c≤d) (lo : j.a<a) (hi : b<j.b)
    (rp : 0<ρ) (Wp : 0<W) (sep : 2*ρ≤W) (hs : |s|=1) (Mp : 0≤M)
    (Sp : 0≤S) (Ep : 0≤E) (z : ℝ→ℝ) (Kz : ℝ≥0) (zL : LipschitzWith Kz z)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (buffer : ∀ x∈Ioo c d,∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (slope : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|)
    (left right anchor : ℝ→ℝ) (anchorM : Measurable anchor)
    (pad : ∀ t∈Icc a b,Icc (left t) (right t)⊆Icc c d)
    (within : ∀ t∈Icc a b,anchor t∈Icc (left t) (right t))
    (guard : ∀ t∈Icc a b,∀ x,s*(x-z t)∈Icc ρ (4*W) → x∈Ioo c d)
    (footInside : ∀ t∈Icc a b,∀ x,s*(x-z t)∈Icc ρ (4*W) →
      ∀ y,|y-x|≤4*j.age*(j.L:ℝ) → y∈Icc (left t) (right t)) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let p := fun t => deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    let ζ := fun w : ℝ×ℝ=>deepWingAsymmetricCutoff ρ W (s*(w.2-z w.1))
    let S₁ := (ρ*(ρ⁻¹)^1+(W/4)*((W/4)⁻¹)^1)*(∫ x, |iteratedDeriv 1 Real.smoothTransition x|)
    let S₃ := (ρ*(ρ⁻¹)^3+(W/4)*((W/4)⁻¹)^3)*(∫ x, |iteratedDeriv 3 Real.smoothTransition x|)
    let D := 2*j.age*S*(M+j.L)
    (∀ t∈Icc a b,∀ x∈Icc c d,|U t x|≤M) →
    (∀ t∈Icc a b,∀ x∈Icc (left t) (right t),|p t x-p t (anchor t)|≤S) →
    (∀ t∈Icc a b,∀ y∈Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)),
      (∃ w,∀ x∈Icc j.u j.v,H t y+w*(x-y)-(x-y)^2/(2*j.age)≤H t x) →
      |j.ownLinearError (t,y)|≤E) →
    ∃ m : ℝ→ℝ, Measurable m ∧ (∀ t∈Icc a b,m t=p t (anchor t)) ∧
      (∫ t in a..b,∫ x in c..d,ζ (t,x)*(U t x-m t)^2)≤
        4*(D*(4*W))+(b-a)*(4*((M+j.L)*(S₁+S₃)+(E+S^2/2)*(4*W)+
          D*(Kz+j.L)*S₁)+2*S^2*(4*W)) := by
  intro H U p ζ S₁ S₃ D cap osc source
  obtain ⟨ζC,ζac,bt,bx,move,sm,pos,_,off,width,jets⟩ :=
    actual_deep_wing_moving_asymmetric_test ab cd rp Wp sep hs z Kz zL guard
  have sm₃ (t : ℝ) (_ : t∈Icc a b) : ContDiff ℝ 3 (fun x=>ζ (t,x)) := (sm t).of_le (by simp)
  have ext (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈({c,d}:Set ℝ)) :
      s*(x-z t)∉Icc ρ (4*W) := by
    intro h
    have H := guard t ht x h
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact lt_irrefl _ H.1
    · exact lt_irrefl _ H.2
  have edges (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈({c,d}:Set ℝ)) :
      ζ (t,x)=0 ∧ deriv (fun y=>ζ (t,y)) x=0 ∧
        deriv (deriv (fun y=>ζ (t,y))) x=0 := by
    have B := off t x (ext t ht x hx)
    exact ⟨by simpa only [iteratedDeriv_zero] using B 0,
      by simpa only [iteratedDeriv_one] using B 1,
      by simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using B 2⟩
  have Qx (t : ℝ) (ht : t∈Icc a b) :
      (∫ x in c..d, |deriv (fun y=>ζ (t,y)) x|)≤S₁ := by
    simpa only [S₁,iteratedDeriv_one] using jets t ht 1 (by decide)
  have Qxxx (t : ℝ) (ht : t∈Icc a b) :
      (∫ x in c..d, |deriv (deriv (deriv (fun y=>ζ (t,y)))) x|)≤S₃ := by
    simpa only [S₃,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using jets t ht 3 (by decide)
  have active (t : ℝ) (x : ℝ)
      (hx : ζ (t,x)≠0 ∨ deriv (fun y=>ζ (t,y)) x≠0) : s*(x-z t)∈Icc ρ (4*W) := by
    by_contra h
    rcases hx with Z|Z
    · apply Z
      simpa only [iteratedDeriv_zero] using off t x h 0
    · apply Z
      simpa only [iteratedDeriv_one] using off t x h 1
  have foot (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (_hx : x∈Icc c d) (act : ζ (t,x)≠0) :
      |j.ownFootError (t,x)|≤E :=
    j.wing_actual_foot_error_of_contact ap ⟨lo.le.trans ht.1,ht.2.trans hi.le⟩ Jp
      (fun y hy=>room (pad t ht (footInside t ht x (active t x (Or.inl act)) y hy)))
      (source t ht)
  exact j.wing_actual_moving_platform_variance ap Jp ab cd lo hi room buffer K slope ζ ζC
    ζac sm₃ edges (fun t _ x _=>(pos t x).1) Mp Kz.coe_nonneg Ep Sp
    left right anchor anchorM pad within bt bx (move.mono (fun _ q x _=>q x)) width Qx Qxxx cap
    (fun t ht x _ hs=>footInside t ht x (active t x hs)) osc foot

end KS.Stability
