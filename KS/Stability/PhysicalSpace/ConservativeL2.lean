import KS.Stability.Estimates.ConservativeSolvable

open scoped NNReal
namespace KS.Stability

/-- Conservative slope flow on the whole finite time interval for every real
L² initial slope, with uniqueness among all continuous L² mild solutions. -/
theorem physical_conservative_L2 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) : SlopeSolvable (shiftedKSHeightSlope φ hφ s T) := by
  let B := s+T
  obtain ⟨d,hd,_,hstep⟩ := exists_uniform_physical_linearized_step φ hφ B
  have short (r A : ℝ≥0) (hr : r ≤ B) (hA : A ≤ d) :
      SlopeSolvable (shiftedKSHeightSlope φ hφ r A) :=
    slope_solvable_short _ (real_shiftedKSHeightSlope φ hφ r A) (hstep r hr A hA)
  have hs : s ≤ B := le_add_of_nonneg_right (zero_le : 0 ≤ T)
  have build (n : ℕ) : ∀ A : ℝ≥0, s+A ≤ B → A ≤ (n+1 : ℝ≥0)*d →
      SlopeSolvable (shiftedKSHeightSlope φ hφ s A) := by
    induction n with
    | zero =>
      intro A _ hA
      exact short s A hs (by simpa using hA)
    | succ n ih =>
      intro A hAB hA
      by_cases hAd : A ≤ d
      · exact short s A hs hAd
      · let a := A-d
        have ha : a+d=A := tsub_add_cancel_of_le (le_of_not_ge hAd)
        have haA : a ≤ A := tsub_le_self
        have hh : a ≤ (n+1 : ℝ≥0)*d := by
          apply (tsub_le_iff_right).mpr
          convert hA using 1
          push_cast
          ring
        have H₀ := ih a ((add_le_add (le_refl s) haA).trans hAB) hh
        have H₁ := short (s+a) d ((add_le_add (le_refl s) haA).trans hAB) le_rfl
        rw [← ha]
        apply slope_solvable_join a d
        · exact H₀
        · have e : shiftTrajectory (le_refl (a+d)) (shiftedKSHeightSlope φ hφ s (a+d)) =
              shiftedKSHeightSlope φ hφ (s+a) d := by
            apply ContinuousMap.ext
            intro t
            change h1D1 (globalHeight φ hφ (s+(a+timeNNReal t))) =
              h1D1 (globalHeight φ hφ ((s+a)+timeNNReal t))
            rw [add_assoc]
          rwa [e]
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  exact build n T le_rfl ((div_le_iff₀ hd).mp
    (hn.le.trans (le_add_of_nonneg_right (zero_le : (0:ℝ≥0) ≤ 1))))

end KS.Stability