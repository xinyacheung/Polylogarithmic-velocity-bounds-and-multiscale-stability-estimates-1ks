import KS.Stability.Reverse.JointPhysicalStaticCoreGap
import KS.Stability.Reverse.JointMatchedFormContinuity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Transfer the exact normalized static certificate to all three actual
cell coefficients at their physical scales with an explicit matching debit. -/
theorem reverse_joint_perturbed_static_core_gap {κ C : ℝ} (hk : 0<κ) (cp : 0≤C) :
    ∃ B : ℝ,0≤B ∧ ∀ (w b v : ℝ → ℝ) (ν H : ℝ),0≤H →
    Continuous w → Continuous b → Continuous v →
    (∀ x,H≤|x| → |b x|≤C*Real.exp (-κ*|x|) ∧ |v x|≤C*Real.exp (-κ*|x|)) →
    (∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      ν*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,w x*(deriv (deriv G) x)^2+b x*(deriv G x)^2+v x*(G x)^2) →
    ∀ (ξ k δ : ℝ),0<k → 0≤δ → 1≤H → ∀ (F : ℝ → ℝ),ContDiff ℝ 1 F →
    let l := ξ-H/k
    let u := ξ+H/k
    let y := fun x => k*(x-ξ)
    AbsolutelyContinuousOnInterval (deriv F) l u → IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u →
    ∀ (W D P : ℝ → ℝ),Measurable W → Measurable D → Measurable P →
    (∀ x∈Icc l u,|W x-w (y x)|≤δ ∧ |D x-k^2*b (y x)|≤δ*k^2 ∧ |P x-k^4*v (y x)|≤δ*k^4) →
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    (ν-B*Real.exp (-(κ/2)*H)-17*H^4*δ)*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E)≤
      ∫ x in l..u,W x*(deriv (deriv F) x)^2+D x*(deriv F x)^2+P x*(F x)^2 := by
  obtain ⟨B,hB,T⟩ := reverse_joint_physical_static_core_gap hk cp
  refine ⟨B,hB,?_⟩
  intro w b v ν H hp cw cb cv tail gap ξ k δ kp dp hh F cf l u y ac iq W D P mW mD mP matchJ E
  let R := fun x => w (y x)*(deriv (deriv F) x)^2+k^2*b (y x)*(deriv F x)^2+k^4*v (y x)*(F x)^2
  let d₄ := fun x => W x-w (y x)
  let d₂ := fun x => D x-k^2*b (y x)
  let d₀ := fun x => P x-k^4*v (y x)
  let J := fun x => d₄ x*(deriv (deriv F) x)^2+d₂ x*(deriv F x)^2+d₀ x*(F x)^2
  have cy : Continuous y := continuous_const.mul (continuous_id.sub continuous_const)
  have MD₄ : Measurable d₄ := mW.sub (cw.comp cy).measurable
  have MD₂ : Measurable d₂ := mD.sub (measurable_const.mul (cb.comp cy).measurable)
  have MD₀ : Measurable d₀ := mP.sub (measurable_const.mul (cv.comp cy).measurable)
  have X := reverse_joint_matched_form_continuity F d₄ d₂ d₀ k H ξ δ kp hh dp MD₄ MD₂ MD₀ cf.continuous
    cf.contDiffOn.absolutelyContinuousOnInterval ac iq matchJ
  let N := k^3*(F ξ)^2+k*(deriv F ξ)^2+E
  change IntervalIntegrable J volume l u ∧ |∫ x in l..u,J x|≤17*H^4*δ*N at X
  have base := T w b v ν H hp cw cb cv tail gap ξ k kp F cf ac iq
  change (ν-B*Real.exp (-(κ/2)*H))*N≤∫ x in l..u,R x at base
  have ir : IntervalIntegrable R volume l u :=
    ((iq.continuousOn_mul (cw.comp cy).continuousOn).add
      ((((continuous_const.mul (cb.comp cy)).continuousOn).mul (ac.continuousOn.pow 2)).intervalIntegrable)).add
        (((continuous_const.mul (cv.comp cy)).mul (cf.continuous.pow 2)).intervalIntegrable _ _)
  have eq : (fun x => W x*(deriv (deriv F) x)^2+D x*(deriv F x)^2+P x*(F x)^2)=fun x => R x+J x := by
    funext x; dsimp only [R,J,d₄,d₂,d₀]; ring
  rw [eq,intervalIntegral.integral_add ir X.1]
  change _*N≤_
  linarith only [base,(abs_le.mp X.2).1]
end KS.Stability
