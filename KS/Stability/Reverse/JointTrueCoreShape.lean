import KS.Stability.Reverse.JointNormalizedJetDistance
namespace KS.Stability

/-- Raw physical jets matched at the frozen scale control the actual sampled
denominator, including decay of the first two spatial derivatives. -/
theorem reverse_joint_true_core_shape {k δ η B a m mₛ u τ : ℝ} (hk : 0<k)
    (hδ : 0≤δ) (hδ₁ : δ≤1) (hη : η≤1/2) (hB : 1≤B) (ht : 0≤τ)
    (ha : |a/k^3-1|≤η) (hm : |(m-mₛ)/k^3|≤η)
    (J R : ℕ → ℝ) (s : ℝ) (u₀ : |(u-mₛ)/k^3-s|≤δ) (s₀ : |s|≤B)
    (jets : ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |J i/(k^3*k^i)-R i|≤δ)
    (bounds : ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |R i|≤B)
    (tail : ∀ (i : ℕ), 1 ≤ i → i ≤ 2 → |R i|≤B*τ) :
    |(u-m)/a|≤2*(2*(B+1)) ∧
    (∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |J i/a|≤(2*(B+1))*k^i) ∧
    (∀ (i : ℕ), 1 ≤ i → i ≤ 2 → |J i/a|≤(2*(B+1))*k^i*(τ+δ)) := by
  have K : 0<k^3 := pow_pos hk _
  have half : 1/2≤a/k^3 := by linarith [(abs_le.mp ha).1]
  have A : 0<a := by have := (le_div_iff₀ K).mp half; linarith
  have den (v c : ℝ) (cp : 0≤c) (h : |v/k^3|≤c) : |v/a|≤2*c := by
    rw [abs_div,abs_of_pos K,div_le_iff₀ K] at h
    rw [abs_div,abs_of_pos A,div_le_iff₀ A]
    have hka : k^3≤2*a := by linarith [(le_div_iff₀ K).mp half]
    nlinarith only [h,mul_le_mul_of_nonneg_left hka cp]
  have rbound (i : ℕ) (b : ℝ) (hp : 0≤b) (h : |J i/(k^3*k^i)|≤b) : |J i/a|≤(2*b)*k^i := by
    have kn := pow_pos hk i
    have raw : |J i/k^3|≤b*k^i := by
      rwa [← div_div,abs_div,abs_of_pos kn,div_le_iff₀ kn] at h
    simpa only [mul_assoc] using den (J i) (b*k^i) (mul_nonneg hp kn.le) raw
  have tri (x y b : ℝ) (hx : |x-y|≤δ) (hy : |y|≤b) : |x|≤b+δ := by
    linarith only [abs_sub_abs_le_abs_sub x y,hx,hy]
  constructor
  · have ux := tri _ _ _ u₀ s₀
    have hsum : |(u-m)/k^3|≤B+δ+η := by
      rw [show (u-m)/k^3=(u-mₛ)/k^3-(m-mₛ)/k^3 by ring]
      exact (abs_sub _ _).trans (add_le_add ux hm) 
    apply (den _ (2*(B+1)) (by linarith) _)
    linarith
  constructor
  · intro i hi h4
    apply rbound _ _ (by linarith)
    exact (tri _ _ _ (jets i hi h4) (bounds i hi h4)).trans (by linarith)
  · intro i hi h2
    have q := rbound i (B*τ+δ) (by positivity) (tri _ _ _ (jets i hi (by omega)) (tail i hi h2))
    have s : B*τ+δ≤(B+1)*(τ+δ) := by nlinarith only [ht,mul_nonneg (by linarith : 0≤B) hδ]
    calc
      _ ≤ _ := q
      _ ≤ (2*((B+1)*(τ+δ)))*k^i := by gcongr
      _ = _ := by ring
end KS.Stability
