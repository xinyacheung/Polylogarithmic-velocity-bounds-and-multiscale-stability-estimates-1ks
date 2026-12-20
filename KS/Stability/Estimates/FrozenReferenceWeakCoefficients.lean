import KS.Stability.Estimates.ReferenceSpatialPolynomialBudget

namespace KS.Stability

/-- Weak jets, normalized at the actual amplitude, bound the two
frozen coefficients at the weak frequency. No absolute upper bound
on the height itself or on the velocity is used in this polynomial. -/
theorem frozen_reference_weak_coefficients (f J : ℕ → ℝ) (A B k w q : ℝ)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k)
    (hw : |w| ≤ 1) (hq : |q| ≤ B*k^4)
    (hf : ∀ i, 1 ≤ i → i ≤ 4 → |f i| ≤ A)
    (hj : ∀ i, 1 ≤ i → i ≤ 4 → |J i| ≤ B*k^i) :
    let F₂ := f 1*J 2+f 2*(J 1)^2
    let F₄ := f 1*J 4+4*f 2*J 1*J 3+3*f 2*(J 2)^2+
      6*f 3*(J 1)^2*J 2+f 4*(J 1)^4
    let T₀ := F₄+F₂-w*q+f 1*(J 4+J 2)
    |F₂| ≤ 3*A*B^2*k^2 ∧ |T₀| ≤ (42*A*B^4+B)*k^4 := by
  dsimp only
  let F₂ := f 1*J 2+f 2*(J 1)^2
  let F₄ := f 1*J 4+4*f 2*J 1*J 3+3*f 2*(J 2)^2+
      6*f 3*(J 1)^2*J 2+f 4*(J 1)^4
  let T₀ := F₄+F₂-w*q+f 1*(J 4+J 2)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have B0 : 0 ≤ B := zero_le_one.trans hB
  let fs := fun i => if 1 ≤ i ∧ i ≤ 4 then f i else 0
  let Js := fun i => if 1 ≤ i ∧ i ≤ 4 then J i/k^i else 0
  have hs (i : ℕ) : |fs i| ≤ A := by
    by_cases h : 1 ≤ i ∧ i ≤ 4
    · simpa only [fs,ite_eq_left h] using hf i h.1 h.2
    · simp [fs,h,hA]
  have hJs (i : ℕ) : |Js i| ≤ B := by
    by_cases h : 1 ≤ i ∧ i ≤ 4
    · simp only [Js,ite_eq_left h,abs_div,abs_of_pos (pow_pos hk₀ i)]
      exact (div_le_iff₀ (pow_pos hk₀ i)).mpr (hj i h.1 h.2)
    · simp [Js,h,B0]
  have h0 (i : ℕ) : |(0 : ℝ)-Js i| ≤ B := by
    simpa only [zero_sub,abs_neg] using hJs i
  obtain ⟨H₂,H₄⟩ := reference_spatial_polynomial_error fs (fun _ => 0) Js A B B hA hB B0 hs
    (fun _ => by simpa only [abs_zero] using B0) hJs h0
  have hn₂ := mul_le_mul_of_nonneg_right H₂ (pow_nonneg hk₀.le 2)
  have hn₄ := mul_le_mul_of_nonneg_right H₄ (pow_nonneg hk₀.le 4)
  norm_num [fs,Js] at hn₂ hn₄
  have e₂ : (f 1*(J 2/k^2)+f 2*(J 1/k)^2)*k^2 = F₂ := by dsimp [F₂]; field_simp [hk₀.ne']
  have e₄ : (f 1*(J 4/k^4)+4*f 2*(J 1/k)*(J 3/k^3)+3*f 2*(J 2/k^2)^2+
      6*f 3*(J 1/k)^2*(J 2/k^2)+f 4*(J 1/k)^4)*k^4 = F₄ := by dsimp [F₄]; field_simp [hk₀.ne']
  have hs' (z : ℝ) (n : ℕ) : |z| * k^n = |z*k^n| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hk₀.le n)]
  have n₂ : (-(f 2*(J 1/k)^2)+ -(f 1*(J 2/k^2)))*k^2 = -F₂ := by
    rw [← e₂]
    ring
  have n₄ : (-(f 4*(J 1/k)^4)+ (-(6*f 3*(J 1/k)^2*(J 2/k^2))+
      (-(3*f 2*(J 2/k^2)^2)+ (-(4*f 2*(J 1/k)*(J 3/k^3))+ -(f 1*(J 4/k^4))))))*k^4 = -F₄ := by
    rw [← e₄]
    ring
  rw [hs' _ 2,n₂,abs_neg] at hn₂
  rw [hs' _ 4,n₄,abs_neg] at hn₄
  have hF₂ : |F₂| ≤ 3*A*B^2*k^2 := hn₂.trans_eq (by ring)
  have hF₄ : |F₄| ≤ 37*A*B^4*k^4 := hn₄.trans_eq (by ring)
  have hk₂ : k^2 ≤ k^4 := pow_le_pow_right₀ hk (by decide)
  have hB₂ : B^2 ≤ B^4 := pow_le_pow_right₀ hB (by decide)
  have hB₁ : B ≤ B^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hB (show (1 : ℕ) ≤ 4 by decide)
  have hp₂ := (hF₂.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hB₂ (show 0 ≤ 3*A by positivity)) hk₂
      (pow_nonneg hk₀.le _) (by positivity)))
  have hpq : |w*q| ≤ B*k^4 := by
    rw [abs_mul]
    exact (mul_le_mul hw hq (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have hJ₄ := hj 4 (by decide) (by decide)
  have hJ₂ := (hj 2 (by decide) (by decide)).trans (mul_le_mul_of_nonneg_left hk₂ B0)
  have hslot : |f 1*(J 4+J 2)| ≤ 2*A*B^4*k^4 := by
    rw [abs_mul]
    have h := (abs_add_le (J 4) (J 2)).trans (add_le_add hJ₄ hJ₂)
    have h' := mul_le_mul (hf 1 (by decide) (by decide)) h (abs_nonneg _) hA
    exact h'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hB₁ (show 0 ≤ 2*A*k^4 by positivity)])
  have hneg : |-(w*q)| ≤ B*k^4 := by simpa only [abs_neg] using hpq
  have hsum (x y c d : ℝ) (hx : |x| ≤ c) (hy : |y| ≤ d) : |x+y| ≤ c+d :=
    (abs_add_le x y).trans (add_le_add hx hy)
  have hT := hsum _ _ _ _ (hsum _ _ _ _ (hsum _ _ _ _ hF₄ hp₂) hneg) hslot
  change |F₂| ≤ _ ∧ |T₀| ≤ _
  exact ⟨hF₂,hT.trans_eq (by ring)⟩


end KS.Stability
