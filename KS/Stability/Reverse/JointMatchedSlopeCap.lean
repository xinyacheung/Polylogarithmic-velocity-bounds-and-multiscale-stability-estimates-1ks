import KS.Stability.Reverse.JointFlankCoreSlopes
import KS.Stability.Reverse.JointCenteredCoreSampleJets
import KS.Stability.Reverse.JointTrueCoreShape
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The actual core scale controls the logarithmic flank slope uniformly
under a relative sampling-window bound, independently of the drift speed. -/
theorem reverse_joint_matched_slope_cap {r₀ r₁ B : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hp : 0<1-3*r₁^4/20) (bp : 1≤B) :
    ∃ C J₀ : ℝ,0≤C ∧ 1≤J₀ ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (r K M k speed : ℝ) (hr : 0<r) (_hK : 0<K) (_hM : K≤M) (_hk : 0<k)
      {t : ℝ} (_ht : 0<t) (x δ η mₛ s : ℝ) (R : ℕ → ℝ),
      let U := physicalKSHeightSlope φ hφ t
      let m := physicalTwoFlankCenter φ hφ r hr t
      let a := physicalTwoFlankAmplitude φ hφ r hr K t
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      0≤δ → δ≤1 → η≤1/2 → |a x/k^3-1|≤η → |(m x-mₛ)/k^3|≤η →
      |(U x-mₛ)/k^3-s|≤δ → |s|≤B →
      (∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/(k^3*k^i)-R i|≤δ) →
      (∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |R i|≤B) →
      (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      (∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      J₀*(M/K*r⁻¹/k)≤1 →
      (deriv (fun y => -(Real.log (w y))/2) x)^2≤C*k^2 := by
  obtain ⟨C,cp,S⟩ := reverse_joint_flank_core_slope h₀ h₁ hp (2*(B+1)) (by linarith)
  obtain ⟨J₀,jp,V⟩ := reverse_joint_centered_core_sample_jets
  refine ⟨C^2,J₀,sq_nonneg _,jp,?_⟩
  intro φ hφ r K M k speed hr hK hM hk t ht x δ η mₛ s R U m a w dp ds he amp ctr raw sb jets ref left right fine
  let e := M/K*r⁻¹/k
  have mp := hK.trans_le hM
  have ep : 0≤e := by dsimp only [e]; positivity
  have ze : 0≤J₀*e := mul_nonneg (zero_le_one.trans jp) ep
  have es : e≤1 := ((one_mul e).symm.trans_le (mul_le_mul_of_nonneg_right jp ep)).trans fine
  have par := V φ hφ r K M k speed hr hK hM hk ht x left right es
  have core := reverse_joint_true_core_shape hk dp ds he bp zero_le_one amp ctr
    (fun i => iteratedDeriv i U x) R s raw sb jets ref (fun i hi h₂ => by simpa using ref i hi (by omega))
  have lift : J₀*e≤(2*(B+1))*(J₀*e) :=
    (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith : 1≤2*(B+1)) ze)
  have bound := S φ hφ r hr hK ht x k (J₀*e) hk ze fine core.1 core.2.1
    (fun i hi h4 => ((par i hi h4).1).trans (mul_le_mul_of_nonneg_right lift (pow_nonneg hk.le _))) (fun i hi h4 => (par i hi h4).2)
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) bound 2
end KS.Stability


