import KS.Stability.PhysicalSpace.LinearizedHeightPaste

open MeasureTheory
open scoped NNReal

namespace KS.Stability

/-- Finite induction with a fixed maximum step. The final shortened step lands
on the prescribed physical endpoint and every restart uses its actual H¹ trace. -/
theorem exists_physical_linearizedHeight_finite (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (hP₀ : star (h1ToL2 P₀) = h1ToL2 P₀) :
    ∃ P : C(TimeInterval T, H1), IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P := by
  let B := s + T
  have hsB : s ≤ B := le_add_of_nonneg_right (zero_le : 0 ≤ T)
  obtain ⟨d, hd, _, hstep⟩ := exists_uniform_physical_linearized_step φ₀ hφ B
  have build (n : ℕ) : ∀ A : ℝ≥0, s + A ≤ B → A ≤ (n + 1 : ℝ≥0) * d →
      ∃ P : C(TimeInterval A, H1), IsPhysicalLinearizedHeight φ₀ hφ s A P₀ P := by
    induction n with
    | zero =>
      intro A hAB hA
      have hAd : A ≤ d := by simpa using hA
      exact exists_physical_linearizedHeight_on_admissible_step φ₀ hφ s A
        (hstep s hsB A hAd) P₀ hP₀
    | succ n ih =>
      intro A hAB hA
      by_cases hAd : A ≤ d
      · exact exists_physical_linearizedHeight_on_admissible_step φ₀ hφ s A
          (hstep s hsB A hAd) P₀ hP₀
      · have hdA : d ≤ A := le_of_not_ge hAd
        let a := A - d
        have ha : a + d = A := tsub_add_cancel_of_le hdA
        have haA : a ≤ A := tsub_le_self
        have hany : a ≤ (n + 1 : ℝ≥0) * d := by
          apply (tsub_le_iff_right).mpr
          convert hA using 1
          push_cast
          ring
        obtain ⟨P, hP⟩ := ih a ((add_le_add (le_refl s) haA).trans hAB) hany
        obtain ⟨Q, hQ⟩ := exists_physical_linearizedHeight_on_admissible_step φ₀ hφ
          (s + a) d (hstep (s + a) ((add_le_add (le_refl s) haA).trans hAB) d le_rfl)
          (P (terminalTime a)) (hP.2.1 _)
        have h := hP.paste φ₀ hφ s a d P₀ P Q hQ
        exact ha ▸ ⟨_, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (T / d)
  have he : T ≤ (n + 1 : ℝ≥0) * d := by
    apply (div_le_iff₀ hd).mp
    exact hn.le.trans (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1))
  exact build n T le_rfl he


end KS.Stability
