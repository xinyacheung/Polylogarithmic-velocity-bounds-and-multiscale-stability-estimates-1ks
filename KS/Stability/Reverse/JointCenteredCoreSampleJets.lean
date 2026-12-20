import KS.Stability.Reverse.JointCenteredParameterJets
open Set MeasureTheory SchwartzMap
open scoped BigOperators
namespace KS.Stability

/-- On the true template scale k, the two Galilean-centered sampling windows alone
supply all eight parameter derivative bounds. -/
theorem reverse_joint_centered_core_sample_jets :
    ∃ B : ℝ,1≤B ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r K M k speed : ℝ)
      (hr : 0<r) (_hK : 0<K) (_hM : K≤M) (_hk : 0<k) {t : ℝ} (_ht : 0<t) (x : ℝ),
      let U := physicalKSHeightSlope φ hφ t
      let m := physicalTwoFlankCenter φ hφ r hr t
      let a := physicalTwoFlankAmplitude φ hφ r hr K t
      let e := (M/K*r⁻¹)/k
      (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      (∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      e≤1 → ∀ (i : ℕ), 1 ≤ i → i ≤ 4 →
        |iteratedDeriv i m x/a x|≤B*e*k^i ∧ |iteratedDeriv i a x/a x|≤B*e*k^i := by
  obtain ⟨A,hA,prod⟩ := reverse_joint_centered_parameter_jets
  let B := 1+A
  have bp : 1≤B := by dsimp only [B]; linarith
  refine ⟨B,bp,?_⟩
  intro φ hφ r K M k speed hr hK hM hk t ht x U m a e left right e₁ i hi h4
  have mp := hK.trans_le hM
  have rat : 1≤M/K := (le_div_iff₀ hK).2 (by simpa only [one_mul] using hM)
  have ep : 0≤e := by dsimp only [e]; positivity
  have powe : e^i≤e := by simpa only [pow_one] using pow_le_pow_of_le_one ep e₁ hi
  have common : (M/K*r⁻¹)^i≤e*k^i := by
    have eq : M/K*r⁻¹=e*k := by dsimp only [e]; field_simp
    rw [eq,mul_pow]
    exact mul_le_mul_of_nonneg_right powe (pow_nonneg hk.le _)
  have ka : K≤a x := physicalTwoFlankAmplitude_ge φ hφ r hr hK t x
  have ap := hK.trans_le ka
  obtain ⟨ajet,center⟩ := prod φ hφ r hr K M speed hK hM ht x left right i hi h4
  have mt : M/a x≤M/K := div_le_div_of_nonneg_left mp.le hK ka
  have ratpow : M/K≤(M/K)^i := by simpa only [pow_one] using pow_le_pow_right₀ rat hi
  have cpay : (M/a x)*(r⁻¹)^i≤e*k^i := calc
    _ ≤ (M/K)^i*(r⁻¹)^i := mul_le_mul_of_nonneg_right (mt.trans ratpow) (by positivity)
    _ = _ := (mul_pow _ _ _).symm
    _ ≤ _ := common
  constructor
  · rw [abs_div,abs_of_pos ap]
    calc
      _ ≤ A*M*(r⁻¹)^i/a x := div_le_div_of_nonneg_right center ap.le
      _ = A*((M/a x)*(r⁻¹)^i) := by ring
      _ ≤ B*(e*k^i) := mul_le_mul (by dsimp only [B]; linarith : A≤B) cpay (by positivity) (zero_le_one.trans bp)
      _ = _ := by ring
  · rw [abs_div,abs_of_pos ap]
    calc
      _ ≤ _ := ajet
      _ ≤ B*(e*k^i) := mul_le_mul (by dsimp only [B]; linarith : A≤B) common (by positivity) (zero_le_one.trans bp)
      _ = _ := by ring
end KS.Stability


