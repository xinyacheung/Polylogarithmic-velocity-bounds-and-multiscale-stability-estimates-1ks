import KS.Stability.Flanks.FlankCompositionOddJets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace KS.Stability

/-- Bounded scalar shape derivatives carry through the first four
spatial composition rows at one common physical frequency. -/
theorem reference_composition_deriv_bound (f v : ℝ → ℝ)
    (hf : ContDiff ℝ 4 f) (hv : ContDiff ℝ 4 v)
    (x k A B : ℝ) (hk : 0 ≤ k) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hF : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j f (v x)| ≤ A)
    (hV : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j v x| ≤ B*k^j) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |iteratedDeriv j (fun y => f (v y)) x| ≤ 15*A*B^4*k^j := by
  let F := fun j => iteratedDeriv j f (v x)
  let V := fun j => iteratedDeriv j v x
  have B0 : 0 ≤ B := zero_le_one.trans hB
  have hC (j : ℕ) (hj : j ≤ 4) : B^j ≤ B^4 := pow_le_pow_right₀ hB hj
  have hU (n : ℕ) (a : ℝ) : a ≤ 15 → a*A*B^4*k^n ≤ 15*A*B^4*k^n := by
    intro h
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hA) (pow_nonneg B0 4))
      (pow_nonneg hk n)
  have fB (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) {s C : ℝ} (h : |s| ≤ C) :
      |F n*s| ≤ A*C := by
    rw [abs_mul]
    exact mul_le_mul (hF n hn hn') h (abs_nonneg _) hA
  have m (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) (hj : 1 ≤ j) (hj' : j ≤ 4) :
      |V i*V j| ≤ B^2*k^(i+j) := by
    rw [abs_mul]
    calc
      _ ≤ (B*k^i)*(B*k^j) := mul_le_mul (hV i hi hi') (hV j hj hj') (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have mv (n j : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) (hj : 1 ≤ j) (hj' : j ≤ 4) :
      |F n*V j| ≤ A*B^4*k^j := by
    apply (fB n hn hn' (hV j hj hj')).trans
    have H := hC 1 (by norm_num)
    rw [pow_one] at H
    exact (by
      calc A*(B*k^j) = A*B*k^j := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hA) (pow_nonneg hk _))
  have mm (n i j : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4)
      (hi : 1 ≤ i) (hi' : i ≤ 4) (hj : 1 ≤ j) (hj' : j ≤ 4) :
      |F n*(V i*V j)| ≤ A*B^4*k^(i+j) :=
    (fB n hn hn' (m i j hi hi' hj hj')).trans
      (by calc A*(B^2*k^(i+j)) = A*B^2*k^(i+j) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC 2 (by decide)) hA)
                (pow_nonneg hk _))
  have mm3 (n i j l : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4)
      (hi : 1 ≤ i) (hi' : i ≤ 4) (hj : 1 ≤ j) (hj' : j ≤ 4)
      (hl : 1 ≤ l) (hl' : l ≤ 4) :
      |F n*((V i*V j)*V l)| ≤ A*B^4*k^(i+j+l) := by
    have H : |(V i*V j)*V l| ≤ B^3*k^(i+j+l) := by
      rw [abs_mul]
      calc
        _ ≤ (B^2*k^(i+j))*(B*k^l) :=
          mul_le_mul (m i j hi hi' hj hj') (hV l hl hl') (abs_nonneg _) (by positivity)
        _ = _ := by rw [pow_add k (i+j) l]; ring
    exact (fB n hn hn' H).trans (by
      calc A*(B^3*k^(i+j+l)) = A*B^3*k^(i+j+l) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC 3 (by decide)) hA)
             (pow_nonneg hk _))
  have mm4 : |F 4*(V 1)^4| ≤ A*B^4*k^4 := by
    apply (fB 4 (by decide) (by decide) _).trans_eq
      (show A*(B^4*k^4) = A*B^4*k^4 by ring)
    rw [abs_pow,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [pow_one] using hV 1 (by decide) (by decide)) _
  have s (p q : ℝ) {a b : ℝ} (hp : |p| ≤ a) (hq : |q| ≤ b) : |p+q| ≤ a+b :=
    (abs_add_le p q).trans (add_le_add hp hq)
  have c (z d B' : ℝ) (hd : 0 ≤ d) (hz : |z| ≤ B') : |d*z| ≤ d*B' := by
    rw [abs_mul,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hz hd
  obtain ⟨e₁,e₃⟩ := real_composition_first_third f v hf hv x
  obtain ⟨e₂,e₄⟩ := real_composition_second_fourth f v hf hv x
  intro j hj hj'
  interval_cases j
  · rw [e₁]
    exact (mv 1 1 (by decide) (by decide) (by decide) (by decide)).trans
      (by have H := hU 1 1 (by norm_num); nlinarith only [H])
  · rw [e₂]
    change |F 1*V 2+F 2*(V 1)^2| ≤ _
    rw [pow_two]
    have H := s _ _ (mv 1 2 (by decide) (by decide) (by decide) (by decide))
      (mm 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    norm_num at H
    exact H.trans (by have H' := hU 2 2 (by norm_num); nlinarith only [H'])
  · rw [e₃]
    change |F 1*V 3+3*F 2*V 1*V 2+F 3*(V 1)^3| ≤ _
    rw [show 3*F 2*V 1*V 2 = 3*(F 2*(V 1*V 2)) by ring,pow_succ,pow_two]
    have H := s _ _ (s _ _ (mv 1 3 (by decide) (by decide) (by decide) (by decide))
      (c _ 3 _ (by norm_num) (mm 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
      (mm3 3 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    norm_num at H
    exact H.trans (by have H' := hU 3 5 (by norm_num); nlinarith only [H'])
  · rw [e₄]
    change |F 1*V 4+4*F 2*V 1*V 3+3*F 2*(V 2)^2+
      6*F 3*(V 1)^2*V 2+F 4*(V 1)^4| ≤ _
    rw [show 4*F 2*V 1*V 3 = 4*(F 2*(V 1*V 3)) by ring,
      show 3*F 2*(V 2)^2 = 3*(F 2*(V 2*V 2)) by ring,
      show 6*F 3*(V 1)^2*V 2 = 6*(F 3*((V 1*V 1)*V 2)) by ring]
    have H := s _ _ (s _ _
      (s _ _ (s _ _ (mv 1 4 (by decide) (by decide) (by decide) (by decide))
        (c _ 4 _ (by norm_num) (mm 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
        (c _ 3 _ (by norm_num) (mm 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
        (c _ 6 _ (by norm_num) (mm3 3 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
      mm4
    exact H.trans (le_of_eq (by ring))


end KS.Stability
