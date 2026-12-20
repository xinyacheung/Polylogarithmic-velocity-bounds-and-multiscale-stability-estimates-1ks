import KS.Stability.Reverse.JointActualJetMatchedSlots
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Use the decaying gradient coefficient for the spectrum. The finite
core pays the constant part of the epsilon-gradient as a slot error. -/
theorem separated_scale_receiver_strong_slots (r₀ r₁ B : ℝ) (bp : 1≤B)
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hp : 0<1-3*r₁^4/20) :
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
    let bₛ := -(2*iteratedDeriv 2 wₛ z)
    let pₛ := (iteratedDeriv 4 wₛ z+ε*iteratedDeriv 2 wₛ z-deriv (wₛ*Φ) z)/2
    let raw : Fin 5 → ℝ := ![(U x-mₛ)/k^3,deriv U x/(k^3*k),iteratedDeriv 2 U x/(k^3*k^2),
      iteratedDeriv 3 U x/(k^3*k^3),iteratedDeriv 4 U x/(k^3*k^4)]
    let ref : Fin 5 → ℝ := ![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z]
    let d := 2*(δ+(B+1)*η)+|k⁻¹^2-ε|
    (∀ i,|raw i-ref i|≤δ) → (∀ i,|ref i|≤B) → |(m x-mₛ)/k^3|≤η → |a/k^3-1|≤η → d≤1 →
    let τ:=(L:ℝ)*d+|ε|
    |w x-wₛ z|≤τ ∧ |D-k^2*bₛ|≤τ*k^2 ∧ |P-k^4*pₛ|≤τ*k^4 := by
  obtain ⟨L,step⟩:=reverse_joint_actual_jet_matched_slots r₀ r₁ B bp
  refine ⟨L,?_⟩
  intro Φ cΦ φ hφ r hr K hk t x k z ε δ η mₛ kp dp ep half eb wave U m a v J f w wt C V D P wₛ bₛ pₛ raw ref d jets refb center amp d1 τ
  obtain ⟨wprice,dprice,pprice⟩:=step Φ cΦ φ hφ r hr hk t x k z ε δ η mₛ kp dp ep half eb wave jets refb center amp d1
  have Bnd:=flankReferenceProfile_bounds h₀ h₁ hp (Φ z)
  have ws : |wₛ z|≤1:=by rw [abs_of_pos (Bnd.1.trans_le Bnd.2.1)];exact Bnd.2.2
  have small : (L:ℝ)*d≤τ:=le_add_of_nonneg_right (abs_nonneg ε)
  have di : |D-k^2*(-(ε*wₛ z+2*iteratedDeriv 2 wₛ z))|≤(L:ℝ)*d*k^2:=dprice
  refine ⟨wprice.trans small,?_,pprice.trans (mul_le_mul_of_nonneg_right small (by positivity))⟩
  have de : D-k^2*bₛ=(D-k^2*(-(ε*wₛ z+2*iteratedDeriv 2 wₛ z)))+ -(k^2*ε*wₛ z):=by dsimp only [bₛ];ring
  have price : |-(k^2*ε*wₛ z)|≤k^2*|ε|:=by
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k)]
    exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg k) (abs_nonneg ε)) ws
  rw [de]
  apply (abs_add_le ..).trans
  apply (add_le_add di price).trans_eq
  dsimp only [τ];ring

end KS.Stability
