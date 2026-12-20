import KS.Stability.JointWalls.FixedDeepWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The receiving deep strip actually satisfies the half-depth inequality
pointwise on the *original* observer. This is the slot used by the
physical C¹ reverse-conjugation generator before time integration. -/
theorem joint_wall_fixed_deep_observation :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
      (a b c d X₀ r R κ : ℝ) (_ab : a≤b) (_ja : j.a≤a) (_jb : b≤j.b) (_rp : 0<r) (_r1 : r^2≤1)
      (_early : 0<a-4*r^4),
    let V := (r^3)⁻¹
    let C := 2*B+1/2
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let X := j.age*V^(2-κ)
    X₀∈Icc (j.u+4*j.age*V) (j.v-4*j.age*V) →
    Icc c d ⊆ Icc (j.u+4*j.age*V) (j.v-4*j.age*V) →
    (∀ x∈Icc c d,|x-X₀|≤R) →
    (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (j.u-8*r) (j.v+8*r),|physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤V) →
    X≤H b X₀-twoFootEnvelopeIn (H b) j.age j.u j.v X₀ →
    b-a≤j.age*V^(-κ)/(8*C) → R≤j.age*V^(1-κ)/8 →
    ∀ t∈Icc a b,∀ x∈Icc c d,X/2≤j.bareObservation 0 0 t (x+j.speed*(t-j.epoch)) := by
  obtain ⟨B,hB,jets⟩:=physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨B,hB,?_⟩
  intro φ hφ j a b c d X₀ r R κ ab ja jb rp r1 early V C H X center inner reach slope deep time side t ht x hx
  have vp : 0<V := inv_pos.mpr (pow_pos rp _)
  have cp : 0<C := by dsimp only [C];linarith only [hB]
  let K:=B/r^4+B/r^6+V^2/2
  have K0 : 0≤K := by dsimp only [K];positivity
  have bill := deep_protected_window_freezing_cost j.hAge vp cp (sub_nonneg.mpr ab)
    (protected_height_time_cost rp r1 (zero_le_one.trans hB)) time side
  change 2*K*(b-a)+2*V*R≤X/2 at bill
  have J (s : ℝ) (hs : s∈Icc a b) (y : ℝ) (hy : y∈Icc j.u j.v) :
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch s y|≤V ∧
      |deriv (physicalKSHeightSlope φ hφ s) (y+j.speed*(s-j.epoch))|≤B/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ s) (y+j.speed*(s-j.epoch))|≤B/r^6 := by
    refine ⟨slope s ⟨by linarith only [hs.1,pow_nonneg rp.le 4],hs.2⟩ y
      ⟨by linarith only [hy.1,rp],by linarith only [hy.2,rp]⟩,?_⟩
    have HJ:=jets φ hφ j.speed j.epoch rp r1 early slope s hs y hy
    exact ⟨by simpa only [iteratedDeriv_one] using HJ 1 (by decide),by simpa only [] using HJ 3 (by decide)⟩
  obtain ⟨space,clock⟩:=physicalKS_galilean_height_rectangle_bounds φ hφ j.speed j.epoch
    (early.trans_le (sub_le_self _ (by positivity))) J
  have arg (s : ℝ) (hs : s∈Icc a b) (y : ℝ) (hy : y∈Icc j.u j.v) : |H s y-H b y|≤K*(b-s) := by
    simpa only [abs_sub_comm s b,abs_of_nonneg (sub_nonneg.mpr hs.2)] using clock s hs b ⟨ab,le_rfl⟩ y hy
  have xpositive : 0<X:=mul_pos j.hAge (Real.rpow_pos_of_pos vp _)
  have gap:=finiteTwoFoot_deep_gap_of_frozen_chord j.huv ab j.hAge vp xpositive space arg center deep t ht x (inner hx)
  have g : X/2≤H t x-twoFootEnvelopeIn (H t) j.age j.u j.v x := by
    have tc:=mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) (by positivity : 0≤2*K)
    have sc:=mul_le_mul_of_nonneg_left (reach x hx) (by positivity : 0≤2*V)
    linarith only [gap,bill,tc,sc]
  have equal:=finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge vp.le ⟨ja.trans ht.1,ht.2.trans jb⟩ (inner hx) (space t ht)
  change X/2≤finiteClippedEnvelopeGap H j.hab j.huv j.age (t,x+j.speed*(t-j.epoch)+0*(t-0)-j.speed*(t-j.epoch))
  rw [show x+j.speed*(t-j.epoch)+0*(t-0)-j.speed*(t-j.epoch)=x by ring,equal]
  exact g
end KS.Stability
