import KS.Stability.Reverse.JointActualMatchedSlots
import KS.Stability.Reverse.JointNormalizedJetDistance
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Raw four-jet closeness at physical wave scale k together with the actual flank
center and amplitude errors implies coefficient closeness with a single constant. -/
theorem reverse_joint_actual_jet_matched_slots (r₀ r₁ B : ℝ) (bp : 1≤B) :
    ∃ L : NNReal,∀ (Φ : ℝ → ℝ),ContDiff ℝ 4 Φ →
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ) (hr : 0<r) {K : ℝ},0<K →
    ∀ (t x k z ε δ η mₛ : ℝ),0<k → 0≤δ → 0≤η → η≤1/2 → |ε|≤B →
    iteratedDeriv 4 Φ z+ε*iteratedDeriv 2 Φ z+Φ z*deriv Φ z=0 →
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a := physicalTwoFlankAmplitude φ hφ r hr K t x
    let _v := (U x-m x)/a
    let _J := fun n => iteratedDeriv n U x/a
    let f := flankReferenceProfile r₀ r₁
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let wt := deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt
    let D := -(w x+2*(iteratedDeriv 2 w x-C.spatialError x))
    let P := (V-C.pressureError x)/2
    let wₛ := fun y => f (Φ y)
    let bₛ := -(ε*wₛ z+2*iteratedDeriv 2 wₛ z)
    let pₛ := (iteratedDeriv 4 wₛ z+ε*iteratedDeriv 2 wₛ z-deriv (wₛ*Φ) z)/2
    let raw : Fin 5 → ℝ := ![(U x-mₛ)/k^3,deriv U x/(k^3*k),iteratedDeriv 2 U x/(k^3*k^2),
      iteratedDeriv 3 U x/(k^3*k^3),iteratedDeriv 4 U x/(k^3*k^4)]
    let ref : Fin 5 → ℝ := ![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z]
    let d := 2*(δ+(B+1)*η)+|k⁻¹^2-ε|
    (∀ i,|raw i-ref i|≤δ) → (∀ i,|ref i|≤B) → |(m x-mₛ)/k^3|≤η → |a/k^3-1|≤η → d≤1 →
    |w x-wₛ z|≤(L:ℝ)*d ∧ |D-k^2*bₛ|≤((L:ℝ)*d)*k^2 ∧ |P-k^4*pₛ|≤((L:ℝ)*d)*k^4 := by
  obtain ⟨L,step⟩ := reverse_joint_actual_matched_slots r₀ r₁ (B+1)
  refine ⟨L,?_⟩
  intro Φ cΦ φ hφ r hr K hK t x k z ε δ η mₛ kp dp ep e₁ eb wave U m a v J f w wt C V D P wₛ bₛ pₛ raw ref d jets refb center amp d₁
  let α := a/k^3
  let sh := (m x-mₛ)/k^3
  have ap : a≠0 := (hK.trans_le (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)).ne'
  have e : v=(raw 0-sh)/α := by
    change (U x-m x)/a=((U x-mₛ)/k^3-(m x-mₛ)/k^3)/(a/k^3)
    field_simp; ring
  have H := reverse_joint_normalized_jet_distance raw ref v sh α (k⁻¹^2) ε B δ η bp dp ep e₁ jets refb center amp eb e
  let X : Fin 7 → ℝ := ![v,J 1/k,J 2/k^2,J 3/k^3,J 4/k^4,a/k^3,k⁻¹^2]
  let Xₛ : Fin 7 → ℝ := ![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z,1,ε]
  have equal : (![v,raw 1/α,raw 2/α,raw 3/α,raw 4/α,α,k⁻¹^2] : Fin 7 → ℝ)=X := by
    have q1 : raw 1/α=J 1/k := by
      change (deriv U x/(k^3*k))/(a/k^3)=(iteratedDeriv 1 U x/a)/k
      rw [iteratedDeriv_one]; field_simp
    have q2 : raw 2/α=J 2/k^2 := by
      change (iteratedDeriv 2 U x/(k^3*k^2))/(a/k^3)=(iteratedDeriv 2 U x/a)/k^2
      field_simp
    have q3 : raw 3/α=J 3/k^3 := by
      change (iteratedDeriv 3 U x/(k^3*k^3))/(a/k^3)=(iteratedDeriv 3 U x/a)/k^3
      field_simp
    have q4 : raw 4/α=J 4/k^4 := by
      change (iteratedDeriv 4 U x/(k^3*k^4))/(a/k^3)=(iteratedDeriv 4 U x/a)/k^4
      field_simp
    rw [q1,q2,q3,q4]
  change dist _ Xₛ≤d ∧ Xₛ∈Metric.closedBall 0 B ∧ _∈Metric.closedBall 0 (B+d) at H
  rw [equal] at H
  have hs : Xₛ∈Metric.closedBall 0 (B+1) := H.2.1.trans (by linarith : B≤B+1)
  have hx : X∈Metric.closedBall 0 (B+1) := H.2.2.trans (by linarith only [d₁] : B+d≤B+1)
  exact step Φ cΦ φ hφ r hr hK t x k z ε d kp wave hx hs H.1
end KS.Stability
