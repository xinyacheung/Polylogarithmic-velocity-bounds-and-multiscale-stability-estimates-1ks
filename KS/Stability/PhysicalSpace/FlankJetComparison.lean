import KS.Stability.PhysicalSpace.FlankNormalizedSpatialBudget

namespace KS.Stability

private theorem abs_sub_sum (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [abs_neg, sub_eq_add_neg] using abs_add_le x (-y)

/-- Convert the dimensionless background jet estimates to the three bounds
used by the frozen-coefficient comparison. The center jet is paid once,
and the perturbation parameter multiplies the actual error. -/
theorem physicalTwoFlank_normalizedSpatial_frozen_budget (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 0 < t)
    (x k B ε : ℝ) (hk : 0 < k) (hB : 1 ≤ B) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a := physicalTwoFlankAmplitude φ hφ r hr K t
    let v := fun y => (U y-m y)/a y
    |v x| ≤ 2*B →
    (∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n U x / a x| ≤ B*k^n) →
    (∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n m x / a x| ≤ B*ε*k^n) →
    (∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n a x / a x| ≤ ε*k^n) →
    ∀ n, 1 ≤ n → n ≤ 4 →
      |iteratedDeriv n v x| ≤ (1+2*(16*17^3)+1)*B*k^n ∧
      |iteratedDeriv n U x/a x| ≤ (1+2*(16*17^3)+1)*B*k^n ∧
      |iteratedDeriv n v x-iteratedDeriv n U x/a x| ≤ (2*(16*17^3)+1)*B*ε*k^n := by
  dsimp only
  intro hv hu hm ha n hn hn4
  let U := physicalKSHeightSlope φ hφ t
  let m := physicalTwoFlankCenter φ hφ r hr t
  let a := physicalTwoFlankAmplitude φ hφ r hr K t
  let v := fun y => (U y-m y)/a y
  have ha0 : 0 < a x := lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)
  have hc : ∀ i, 0 < i → i ≤ 4 → |iteratedDeriv i U x-iteratedDeriv i m x| ≤ (2*B)*(a x*k^i) := by
    intro i hi hi4
    have hu' := hu i hi hi4
    have hm' := hm i hi hi4
    have hk' : 0 ≤ k^i := pow_nonneg hk.le _
    rw [abs_div,abs_of_pos ha0] at hu' hm'
    apply (abs_sub_sum _ _).trans
    have he : B*ε ≤ B := by nlinarith [mul_nonneg (sub_nonneg.mpr hε₁) (zero_le_one.trans hB)]
    have hm'' := hm'.trans (mul_le_mul_of_nonneg_right he hk')
    have h := add_le_add ((div_le_iff₀ ha0).mp hu') ((div_le_iff₀ ha0).mp hm'')
    convert h using 1
    ring
  have hA : ∀ i, 0 < i → i ≤ 4 → |iteratedDeriv i a x| ≤ ε*(a x*k^i) := by
    intro i hi hi4
    have h := ha i hi hi4
    rw [abs_div,abs_of_pos ha0] at h
    convert (div_le_iff₀ ha0).mp h using 1
    ring
  have h := physicalTwoFlank_normalizedSpatial_jet_budget φ hφ r hr hK ht x k (2*B) ε hk
    (by positivity) hε hε₁ hv hc hA n hn hn4
  have h17 : (17 : ℝ)^(n-1) ≤ 17^3 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk' : 0 ≤ k^n := pow_nonneg hk.le _
  have h' : |iteratedDeriv n v x-(iteratedDeriv n U x-iteratedDeriv n m x)/a x|
      ≤ (2*(16*17^3))*B*ε*k^n := h.trans (by
        nlinarith only [mul_le_mul_of_nonneg_right h17 (show 0 ≤ B*ε*k^n by positivity)])
  have hdiff : |iteratedDeriv n v x-iteratedDeriv n U x/a x| ≤ (2*(16*17^3)+1)*B*ε*k^n := by
    rw [show iteratedDeriv n v x-iteratedDeriv n U x/a x =
      (iteratedDeriv n v x-(iteratedDeriv n U x-iteratedDeriv n m x)/a x) -
        iteratedDeriv n m x/a x by rw [sub_div]; ring]
    exact (abs_sub_sum _ _).trans ((add_le_add h' (hm n hn hn4)).trans (by ring_nf; rfl))
  change |iteratedDeriv n v x| ≤ _ ∧ |iteratedDeriv n U x/a x| ≤ _ ∧ _
  refine ⟨?_,?_,hdiff⟩
  · have H := (abs_add_le (iteratedDeriv n v x-iteratedDeriv n U x/a x)
      (iteratedDeriv n U x/a x)).trans (add_le_add hdiff (hu n hn hn4))
    rw [sub_add_cancel] at H
    exact H.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hε₁) (show 0 ≤ B*k^n by positivity)])
  · exact (hu n hn hn4).trans (by nlinarith only [show 0 ≤ B*k^n by positivity])


end KS.Stability
