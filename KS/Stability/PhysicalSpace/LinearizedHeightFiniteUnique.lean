import KS.Stability.PhysicalSpace.LinearizedHeightFinite
import KS.Stability.PhysicalSpace.LinearizedHeightRestart

open scoped NNReal

namespace KS.Stability

/-- Finite-time weak uniqueness follows by actual trace restart at one
uniform step. There is no assumption of a bounded inverse derivative on L². -/
theorem physicalLinearizedHeight_unique_finite (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P Q : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P)
    (hQ : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ Q) : P = Q := by
  let B := s + T
  have hsB : s ≤ B := le_add_of_nonneg_right (zero_le : 0 ≤ T)
  obtain ⟨d, hd, _, hstep⟩ := exists_uniform_physical_linearized_step φ₀ hφ B
  have aux (n : ℕ) : ∀ A : ℝ≥0, s + A ≤ B → A ≤ (n + 1 : ℝ≥0) * d →
      ∀ P Q : C(TimeInterval A, H1),
      IsPhysicalLinearizedHeight φ₀ hφ s A P₀ P →
      IsPhysicalLinearizedHeight φ₀ hφ s A P₀ Q → P = Q := by
    induction n with
    | zero =>
      intro A _ hA P Q hP hQ
      exact hP.unique_on_admissible_step φ₀ hφ s A P₀ P Q
        (hstep s hsB A (by simpa using hA)) hQ
    | succ n ih =>
      intro A hAB hA P Q hP hQ
      by_cases hAd : A ≤ d
      · exact hP.unique_on_admissible_step φ₀ hφ s A P₀ P Q
          (hstep s hsB A hAd) hQ
      let a := A - d
      have ha : a + d = A := tsub_add_cancel_of_le (le_of_not_ge hAd)
      have haA : a ≤ A := tsub_le_self
      have haa : (0 : ℝ≥0) + a ≤ A := by simpa only [zero_add] using haA
      have hany : a ≤ (n + 1 : ℝ≥0) * d := by
        apply tsub_le_iff_right.mpr
        convert hA using 1
        push_cast
        ring
      have hp := hP.shift φ₀ hφ s A P₀ P haa
      have hq := hQ.shift φ₀ hφ s A P₀ Q haa
      have hstart : shiftTime haa (initialTime a) = initialTime A :=
        Subtype.ext (zero_add (0 : ℝ))
      rw [hstart, hP.1, add_zero] at hp
      rw [hstart, hQ.1, add_zero] at hq
      have hl := ih a ((add_le_add (le_refl s) haA).trans hAB) hany _ _ hp hq
      have hmid : shiftTime haa (terminalTime a) = shiftTime ha.le (initialTime d) :=
        Subtype.ext ((zero_add (a : ℝ)).trans (add_zero (a : ℝ)).symm)
      have hmatch := congrArg (fun C : C(TimeInterval a, H1) => C (terminalTime a)) hl
      change P (shiftTime haa (terminalTime a)) = Q (shiftTime haa (terminalTime a)) at hmatch
      rw [hmid] at hmatch
      have hp' := hP.shift φ₀ hφ s A P₀ P ha.le
      have hq' := hQ.shift φ₀ hφ s A P₀ Q ha.le
      rw [← hmatch] at hq'
      have hr := hp'.unique_on_admissible_step φ₀ hφ (s + a) d _ _ _
        (hstep (s + a) ((add_le_add (le_refl s) haA).trans hAB) d le_rfl) hq'
      apply ContinuousMap.ext
      intro t
      by_cases ht : (t : ℝ) ≤ a
      · let r : TimeInterval a := ⟨t, t.property.1, ht⟩
        have hrt : shiftTime haa r = t := Subtype.ext (zero_add (t : ℝ))
        have h := congrArg (fun C : C(TimeInterval a, H1) => C r) hl
        change P (shiftTime haa r) = Q (shiftTime haa r) at h
        rwa [hrt] at h
      · have hat : (a : ℝ) ≤ t := le_of_not_ge ht
        let r : TimeInterval d := ⟨(t : ℝ) - a, sub_nonneg.mpr hat,
          (sub_le_iff_le_add).mpr (t.property.2.trans_eq (by exact_mod_cast (ha.symm.trans (add_comm a d))) )⟩
        have hrt : shiftTime ha.le r = t := Subtype.ext (add_sub_cancel (a : ℝ) (t : ℝ))
        have h := congrArg (fun C : C(TimeInterval d, H1) => C r) hr
        change P (shiftTime ha.le r) = Q (shiftTime ha.le r) at h
        rwa [hrt] at h
  obtain ⟨n, hn⟩ := exists_nat_gt (T / d)
  have he : T ≤ (n + 1 : ℝ≥0) * d :=
    (div_le_iff₀ hd).mp (hn.le.trans (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1)))
  exact aux n T le_rfl he P Q hP hQ


end KS.Stability
