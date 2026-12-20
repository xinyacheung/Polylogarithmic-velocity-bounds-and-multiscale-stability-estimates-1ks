import KS.Stability.Reverse.JointTrueCoreShape
import KS.Stability.Reverse.JointCenteredCoreSampleJets
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- All pointwise reserve hypotheses use exactly the two microscopic
physical samples, not a second fit or a separate time trajectory. -/
theorem separated_scale_receiver_strong_parameters {B : ℝ} (bp : 1≤B) :
    ∃ J : ℝ,1≤J ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t : ℝ},0<t →
    ∀ (r : ℝ) (rp : 0<r) (K V k speed x ξ mₛ κ δ η : ℝ),0<K → K≤V → 0<k →
    0≤δ → δ≤1 → η≤1/2 →
    let e:=(V/K*r⁻¹)/k
    e≤1 →
    let a:=physicalTwoFlankAmplitude φ hφ r rp K t
    let m:=physicalTwoFlankCenter φ hφ r rp t
    let U:=physicalKSHeightSlope φ hφ t
    let z:=k*(x-ξ)
    let es:=J*e
    let Br:=2*(B+1)
    ∀ Φ : ℝ→ℝ,
    (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤V) →
    (∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤V) →
    |(m x-mₛ)/k^3|≤η → |a x/k^3-1|≤η →
    |(U x-mₛ)/k^3-Φ z|≤δ → |Φ z|≤B →
    (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ z|≤δ) →
    (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ z|≤B) →
    (∀ (i:ℕ), 1 ≤ i → i ≤ 2 → |iteratedDeriv i Φ z|≤B*Real.exp (-(κ*|z|))) →
    |(U x-m x)/a x|≤2*Br ∧
      (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/a x|≤Br*k^i) ∧
      (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i m x/a x|≤Br*es*k^i) ∧
      (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i a x/a x|≤es*k^i) ∧
      (∀ (i:ℕ), 1 ≤ i → i ≤ 2 → |iteratedDeriv i U x/a x|≤Br*k^i*(Real.exp (-(κ*|z|))+δ)) := by
  obtain ⟨J,jp,param⟩:=reverse_joint_centered_core_sample_jets
  refine ⟨J,jp,?_⟩
  intro φ hφ t ht r rp K V k speed x ξ mₛ κ δ η kp KV kpos dp d1 ηh e e1 a m U z es Br Φ left right center amp val ref0 fit bounds decay
  have shape:=reverse_joint_true_core_shape kpos dp d1 ηh bp (Real.exp_pos (-(κ*|z|))).le amp center
    (fun i=>iteratedDeriv i U x) (fun i=>iteratedDeriv i Φ z) (Φ z) val ref0 fit bounds decay
  have pars:=param φ hφ r K V k speed rp kp KV kpos ht x left right e1
  have Vp:=kp.trans_le KV
  have Jp:=zero_lt_one.trans_le jp
  have ep : 0≤es:=by dsimp only [es,e];positivity
  have Big : 1≤Br:=by dsimp only [Br];linarith only [bp]
  refine ⟨shape.1,shape.2.1,?_,fun i hi h4=>(pars i hi h4).2,shape.2.2⟩
  intro i hi h4
  apply (pars i hi h4).1.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg kpos.le _)
  exact le_mul_of_one_le_left ep Big

end KS.Stability
