import KS.Stability.SeparatedScales.ReceiverStrongNormalizer
import KS.Stability.Reverse.JointCenteredSample
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Two true physical wing readings made once at z propagate to the entire
connected comparison interval. Both measured errors use the same z. -/
theorem separated_scale_receiver_strong_one_sample :
    ∃ B : ℝ,0≤B ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t r k K M speed l u z mₛ : ℝ} (_ht : 0<t) (rp : 0<r) (_kp : 0<k) (_Kp : 0<K)
    (_mp : 0≤M) (_strong : 3*K<k^3) (_hz : z∈Icc l u),
    let U:=physicalKSHeightSlope φ hφ t
    let m:=physicalTwoFlankCenter φ hφ r rp t
    let a:=physicalTwoFlankHalfJump φ hφ r rp t
    let A:=physicalTwoFlankAmplitude φ hφ r rp K t
    (∀ x∈Icc l u,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
    (∀ x∈Icc l u,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
    ∀ E : ℝ,|m z-mₛ|≤E → |a z-k^3|≤E →
    ∀ x∈Icc l u,let e:=E+B*M*r⁻¹*|x-z|
    |m x-mₛ|≤e ∧ |a x-k^3|≤e ∧ (e≤k^3/4 →
      |(m x-mₛ)/k^3|≤e/k^3 ∧ |A x/k^3-1|≤e/k^3) := by
  let B:=∫ u,|(schwartzDerivative 1 unitFlankKernel u).re|
  have bp : 0≤B:=integral_nonneg (fun _=>abs_nonneg _)
  refine ⟨B,bp,?_⟩
  intro φ hφ t r k K M speed l u z mₛ ht rp kp Kp mp strong hz U m a A left right E me ae x hx e
  have sample (h : ℝ) (hp : h≠0) (cap : ∀ x∈Icc l u,∀ y,h⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) :
      let S:=fun x=>physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel h hp) x) t
      |S x-S z|≤B*M*(|h|)⁻¹*|x-z|:=by
    intro S
    have dS (y : ℝ) (hy : y∈Icc l u) : ‖deriv S y‖≤B*M*|h|⁻¹:=by
      have v:=reverse_joint_centered_sample φ hφ h hp ht 1 (by decide) y M speed mp (cap y hy)
      rw [iteratedDeriv_one,pow_one] at v
      change |deriv S y|≤_
      calc _ ≤ _ := v
           _ = _ := by dsimp only [B];ring
    have smooth:=(physicalKSFlankSample_spatial_jets φ hφ (physicalFlankKernel h hp) (physicalFlankKernel_spec h hp).1 ht 0).1
    have diff:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=S) (fun y _=>smooth.differentiable (by decide) y) dS (convex_Icc l u) hz hx
    simpa only [Real.norm_eq_abs] using diff
  have LL:=sample r rp.ne' left
  have RR:=sample (-r) (neg_ne_zero.mpr rp.ne') right
  simp only [abs_neg,abs_of_pos rp] at LL RR
  have mc : |m x-m z|≤B*M*r⁻¹*|x-z|:=by
    apply abs_le.mpr
    dsimp only [m,physicalTwoFlankCenter]
    constructor <;> linarith only [(abs_le.mp LL).1,(abs_le.mp LL).2,(abs_le.mp RR).1,(abs_le.mp RR).2]
  have ac : |a x-a z|≤B*M*r⁻¹*|x-z|:=by
    apply abs_le.mpr
    dsimp only [a,physicalTwoFlankHalfJump]
    constructor <;> linarith only [(abs_le.mp LL).1,(abs_le.mp LL).2,(abs_le.mp RR).1,(abs_le.mp RR).2]
  have m' : |m x-mₛ|≤e:=by dsimp only [e];linarith only [abs_sub_le (m x) (m z) mₛ,mc,me]
  have a' : |a x-k^3|≤e:=by dsimp only [e];linarith only [abs_sub_le (a x) (a z) (k^3),ac,ae]
  refine ⟨m',a',?_⟩
  intro small
  have ap:=pow_pos kp 3
  rcases actual_deep_wing_micro_saturation_split φ hφ ht rp Kp ap small a' with weak|⟨_,_,eq,_⟩
  · exact (strong.not_ge weak.2).elim
  · have atx:=eq.self_of_nhds
    change A x=a x at atx
    constructor
    · rw [abs_div,abs_of_pos ap];exact div_le_div_of_nonneg_right m' ap.le
    · rw [atx,show a x/k^3-1=(a x-k^3)/k^3 by field_simp,abs_div,abs_of_pos ap]
      exact div_le_div_of_nonneg_right a' ap.le

end KS.Stability

