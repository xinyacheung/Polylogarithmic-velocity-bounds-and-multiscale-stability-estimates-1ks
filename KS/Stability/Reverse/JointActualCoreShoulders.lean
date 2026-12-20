import KS.Stability.Reverse.JointCoreWithShoulders
import KS.Stability.Reverse.JointClampedGradientPrice
import KS.Stability.Reverse.JointActualWeakShoulder
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- For the physical frozen density a matched core and its weak complement
share the external clamped test. The complete-cell gradient is paid once,
leaving curvature on the full cell and the two free traces of the core. -/
theorem reverse_joint_actual_core_shoulders {r₀ r₁ C_U : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) (cp : 0≤C_U) :
    ∃ B₂ B₀ : ℝ,0≤B₂ ∧ 0≤B₀ ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ)
      (hr : 0<r) (K : ℝ) (_hK : 1≤K) {t : ℝ} (_ht : 0<t)
      (l a b u ν γ tr η : ℝ) (_la : l≤a) (_ab : a≤b) (_bu : b≤u) (_ep : 0<η)
      (F S : ℝ → ℝ) (_cf : ContDiff ℝ 1 F) (_af : AbsolutelyContinuousOnInterval (deriv F) l u)
      (_iq : ∀ p q,IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume p q)
      (_mix : IntervalIntegrable (fun x => F x*deriv (deriv F) x) volume l u) (_fl : F l=0) (_fu : F u=0),
      let U := physicalKSHeightSlope φ hφ t
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
      let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
      let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
      let R := fun x => -w x*(deriv (deriv F) x)^2+(w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-
        V x*(F x)^2/2-(2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2)
      let W := 1+2*B₂*K^(2/3:ℝ)
      let P := B₀*K^(4/3:ℝ)/2
      let m := min (1-3*r₁^4/20) (17/20)
      (∀ x,x∈Icc l a ∨ x∈Icc b u → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j U x|≤C_U*K^(1+(j:ℝ)/3)) →
      (∫ x in a..b,R x)+γ*(∫ x in a..b,S x)≤ -ν*(tr+(∫ x in a..b,(deriv (deriv F) x)^2)) →
      (∫ x in l..u,R x)+γ*(∫ x in a..b,S x)+ν*tr+
        (min ν m-η)*(∫ x in l..u,(deriv (deriv F) x)^2)≤(P+(W/2)^2/η)*(∫ x in l..u,(F x)^2) := by
  obtain ⟨B₂,B₀,b₂,b₀,price⟩ := reverse_joint_actual_weak_shoulder h₀ h₁ hPos cp
  refine ⟨B₂,B₀,b₂,b₀,?_⟩
  intro φ hφ r hr K hK t ht l a b u ν γ tr η la ab bu ep F S cf af iq mix fl fu U w wt C V R W P m weak core
  obtain ⟨cw,cd,cv,eq⟩ := reverse_joint_actual_frozen_coefficients φ hφ r hr (zero_lt_one.trans_le hK) r₀ r₁ ht
  let D := fun x => -(w x+2*(iteratedDeriv 2 w x-C.spatialError x))
  let p := fun x => (V x-C.pressureError x)/2
  change Continuous D at cd
  change Continuous p at cv
  have ir (v z : ℝ) : IntervalIntegrable R volume v z := by
    have I := (iq v z).continuousOn_mul (cw.continuousOn (s:=uIcc v z))
    have J := (cd.mul (cf.continuous_deriv_one.pow 2)).intervalIntegrable (μ:=volume) v z
    have T := (cv.mul (cf.continuous.pow 2)).intervalIntegrable (μ:=volume) v z
    have e : R=fun x => -(w x*(deriv (deriv F) x)^2+D x*(deriv F x)^2+p x*(F x)^2) :=
      funext (fun x => eq x (F x) (deriv F x) (deriv (deriv F) x))
    rw [e]
    exact ((I.add J).add T).neg
  have k₀ := zero_lt_one.trans_le hK
  have wp : 0≤W := by dsimp only [W]; positivity
  have pp : 0≤P := by dsimp only [P]; positivity
  apply reverse_joint_core_with_shoulders R S (fun x => (deriv (deriv F) x)^2)
    (fun x => (deriv F x)^2) (fun x => (F x)^2) la ab bu (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) wp pp ir iq (fun v z => (cf.continuous_deriv_one.pow 2).intervalIntegrable v z)
    (fun v z => (cf.continuous.pow 2).intervalIntegrable v z) core
  · intro x hx
    exact price φ hφ r hr K hK t x (weak x hx) (F x) (deriv F x) (deriv (deriv F) x)
  · exact reverse_joint_clamped_gradient_price F ((la.trans ab).trans bu) wp ep cf af (iq l u) mix fl fu
end KS.Stability
