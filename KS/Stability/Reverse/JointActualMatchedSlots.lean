import KS.Stability.Reverse.JointActualNormalizedSlots
import KS.Stability.Reverse.JointTravelingWaveSlots
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- A true normalized wave jet comparison implies all three signed physical
coefficient comparisons used by the static strong-cell estimate. -/
theorem reverse_joint_actual_matched_slots (r₀ r₁ R : ℝ) :
    ∃ L : NNReal,∀ (Φ : ℝ → ℝ),ContDiff ℝ 4 Φ →
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ) (hr : 0<r) {K : ℝ},0<K →
    ∀ (t x k z ε δ : ℝ),0<k →
    iteratedDeriv 4 Φ z+ε*iteratedDeriv 2 Φ z+Φ z*deriv Φ z=0 →
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a := physicalTwoFlankAmplitude φ hφ r hr K t x
    let v := (U x-m x)/a
    let J := fun n => iteratedDeriv n U x/a
    let f := flankReferenceProfile r₀ r₁
    let X : Fin 7 → ℝ := ![v,J 1/k,J 2/k^2,J 3/k^3,J 4/k^4,a/k^3,k⁻¹^2]
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let wt := deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt
    let D := -(w x+2*(iteratedDeriv 2 w x-C.spatialError x))
    let P := (V-C.pressureError x)/2
    let Xₛ : Fin 7 → ℝ := ![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z,1,ε]
    let wₛ := fun y => f (Φ y)
    let bₛ := -(ε*wₛ z+2*iteratedDeriv 2 wₛ z)
    let pₛ := (iteratedDeriv 4 wₛ z+ε*iteratedDeriv 2 wₛ z-deriv (wₛ*Φ) z)/2
    X∈Metric.closedBall 0 R → Xₛ∈Metric.closedBall 0 R → dist X Xₛ≤δ →
    |w x-wₛ z|≤(L:ℝ)*δ ∧ |D-k^2*bₛ|≤((L:ℝ)*δ)*k^2 ∧ |P-k^4*pₛ|≤((L:ℝ)*δ)*k^4 := by
  obtain ⟨L,hL⟩ := reverse_joint_normalized_frozen_slots _ (flankReferenceProfile_contDiff r₀ r₁) R
  refine ⟨L,?_⟩
  intro Φ cΦ φ hφ r hr K hK t x k z ε δ kp wave U m a v J f X w wt C V D P Xₛ wₛ bₛ pₛ hx hs dx
  have act := reverse_joint_actual_normalized_slots φ hφ r hr hK r₀ r₁ t x k kp
  have model := reverse_joint_traveling_wave_slots f Φ ((flankReferenceProfile_contDiff _ _).of_le (by simp)) cΦ ε z wave
  change frozenWaveSlots f X=(w x,D/k^2,P/k^4) at act
  change frozenWaveSlots f Xₛ=(wₛ z,bₛ,pₛ) at model
  have G := (hL.dist_le_mul _ hx _ hs).trans (mul_le_mul_of_nonneg_left dx L.property)
  change dist (frozenWaveSlots f X) (frozenWaveSlots f Xₛ)≤(L:ℝ)*δ at G
  rw [act,model] at G
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at G
  have rescale (c v d : ℝ) (hc : 0<c) (h : |v/c-d|≤(L:ℝ)*δ) : |v-c*d|≤((L:ℝ)*δ)*c := by
    rw [show v-c*d=(v/c-d)*c by field_simp,abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_right h hc.le
  exact ⟨G.1,rescale _ _ _ (pow_pos kp _) G.2.1,rescale _ _ _ (pow_pos kp _) G.2.2⟩
end KS.Stability
