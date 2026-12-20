import KS.Stability.Estimates.GapSpacetime

open Set MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

/-- On a closed positive-time interval the linear term in the actual height
equation has a uniform whole-line bound. -/
theorem physicalKSHeightLinearTerm_uniform_bound (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (h₀₁ : t₀ ≤ t₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc t₀ t₁, ∀ x,
      |physicalKSHeightLinearTerm φ₀ hφ t x| ≤ B := by
  let a : ℝ≥0 := ⟨t₀ / 2, (half_pos ht₀).le⟩
  let T : ℝ≥0 := ⟨t₁ + 1, add_nonneg (ht₀.le.trans h₀₁) zero_le_one⟩
  have ha : 0 < a := half_pos ht₀
  have haT : a ≤ T := by
    change t₀ / 2 ≤ t₁ + 1
    linarith only [ht₀, h₀₁]
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 a T ha (h1D1 φ₀) u
  let V := mildD2H2Trajectory 0 a T ha haT (h1D1 φ₀) u
  let R : Icc (a : ℝ) (T : ℝ) → ℝ →ᵇ ℂ :=
    fun r => h2Representative1 (U r) + h2Representative1 (V r)
  have hc : Continuous R :=
    (h2Representative1.continuous.comp U.continuous).add
      (h2Representative1.continuous.comp V.continuous)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (((hc.comp (continuous_projIcc : Continuous (Set.projIcc (a : ℝ) (T : ℝ) haT))).norm).continuousOn
      (s := Icc t₀ t₁))
  refine ⟨2 * max 0 B, by positivity, ?_⟩
  intro t ht x
  have htI : t ∈ Icc (a : ℝ) (T : ℝ) :=
    ⟨(half_lt_self ht₀).le.trans ht.1, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  let r : Icc (a : ℝ) (T : ℝ) := ⟨t, htI⟩
  have hs : (fun y => globalHeightRepresentativeTime φ₀ hφ t y) =
      (h1Representative (Φ (includeTimeIntervalFrom a T r)) : ℝ → ℂ) :=
    congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ₀ hφ T (includeTimeIntervalFrom a T r))
  have hd := (heightRepresentative_spatialDerivatives_on_tail a T ha haT φ₀ Φ
    (globalHeight_schwartzIntegral φ₀ hφ T) r).2 x
  have hnorm : ‖R r‖ ≤ B := by
    have h := hB (mem_image_of_mem _ ht)
    exact (congrArg (fun p => ‖R p‖)
      (Set.projIcc_of_mem (a := (a : ℝ)) (b := (T : ℝ)) haT htI)) ▸ h
  have hvalue : |(R r x).re| ≤ max 0 B :=
    (Complex.abs_re_le_norm _).trans
      ((BoundedContinuousFunction.norm_coe_le_norm (R r) x).trans
        (hnorm.trans (le_max_right _ _)))
  unfold physicalKSHeightLinearTerm
  rw [hs, hd.2.1, hd.2.2.2]
  change |-2 * (R r x).re| ≤ 2 * max 0 B
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left hvalue (by norm_num)

/-- A time Lipschitz constant for the gap that is uniform in x, on each
closed positive-time window. This controls the time variation of the
multiplication weight before taking an all-line energy limit. -/
theorem physicalKSHeightGap_uniform_time_lipschitz (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t₀ t₁ : ℝ}
    (hh : 0 < h) (ht₀ : 0 < t₀) (h₀₁ : t₀ ≤ t₁) :
    ∃ K : ℝ≥0, ∀ x : ℝ, LipschitzOnWith K
      (fun t => physicalKSHeightGap φ₀ hφ h t x) (Icc t₀ t₁) := by
  obtain ⟨B, hB, he⟩ := physicalKSHeightLinearTerm_uniform_bound φ₀ hφ ht₀ h₀₁
  obtain ⟨L, hL, hU⟩ := physicalKSHeightSlope_uniform_bound φ₀ hφ ht₀ h₀₁
  let C : ℝ≥0 := ⟨B + L^2 / 2, by positivity⟩
  have hHL (x : ℝ) : LipschitzOnWith C
      (fun t => physicalKSHeight φ₀ hφ t x) (Icc t₀ t₁) := by
    apply (convex_Icc t₀ t₁).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => ((physicalKSHeight_derivative_laws φ₀ hφ (ht₀.trans_le ht.1) x).2).hasDerivWithinAt)
    intro t ht
    let u := physicalKSHeightSlope φ₀ hφ t x
    have hu : u ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) (hU t ht x) 2
    have hbound : |physicalKSHeightLinearTerm φ₀ hφ t x - u ^ 2 / 2| ≤ (C : ℝ) := by
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]
      exact add_le_add (he t ht x) (div_le_div_of_nonneg_right hu (by norm_num))
    exact_mod_cast hbound
  obtain ⟨D, _, hD⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ht₀ h₀₁
  refine ⟨C + C, fun x => ?_⟩
  have hEnv := twoFootEnvelope_lipschitzOn_time (x := x) (L := D) hh hD (fun y _ => hHL y)
  exact (hHL x).sub hEnv


end KS.Stability
