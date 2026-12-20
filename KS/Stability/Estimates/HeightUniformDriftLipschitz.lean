import KS.Stability.PhysicalSpace.LinearizedDriftCommutator

open Set MeasureTheory
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

/-- The drift Lipschitz constant is uniform on the closed positive physical
window, so the radius gain of the commutator is uniform in time there. -/
theorem physicalKSHeightSlope_uniform_lipschitz (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (h₀₁ : t₀ ≤ t₁) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ t₁, LipschitzWith K (physicalKSHeightSlope φ₀ hφ t) := by
  let a : ℝ≥0 := ⟨t₀ / 2, (half_pos ht₀).le⟩
  let T : ℝ≥0 := ⟨t₁ + 1, add_nonneg (ht₀.le.trans h₀₁) zero_le_one⟩
  have ha : 0 < a := half_pos ht₀
  have haT : a ≤ T := by
    change t₀ / 2 ≤ t₁ + 1
    linarith only [ht₀, h₀₁]
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 a T ha (h1D1 φ₀) u
  let R : Icc (a : ℝ) (T : ℝ) → ℝ →ᵇ ℂ := fun r => h2Representative1 (U r)
  have hc : Continuous R := h2Representative1.continuous.comp U.continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (((hc.comp (continuous_projIcc : Continuous (Set.projIcc (a : ℝ) (T : ℝ) haT))).norm).continuousOn
      (s := Icc t₀ t₁))
  let K : ℝ≥0 := ⟨2 * max 0 B, by positivity⟩
  refine ⟨K, ?_⟩
  intro t ht
  have htI : t ∈ Icc (a : ℝ) (T : ℝ) :=
    ⟨(half_lt_self ht₀).le.trans ht.1, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  let r : Icc (a : ℝ) (T : ℝ) := ⟨t, htI⟩
  have hs : (fun y => globalHeightRepresentativeTime φ₀ hφ t y) =
      (h1Representative (Φ (includeTimeIntervalFrom a T r)) : ℝ → ℂ) :=
    congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ₀ hφ T (includeTimeIntervalFrom a T r))
  have hrep : iteratedDeriv 1 (fun y => globalHeightRepresentativeTime φ₀ hφ t y) =
      (h2Representative0 (U r) : ℝ → ℂ) := by
    rw [hs]
    exact funext fun x => ((heightRepresentative_spatialDerivatives_on_tail a T ha haT φ₀ Φ
      (globalHeight_schwartzIntegral φ₀ hφ T) r).2 x).1
  have hd (x : ℝ) :
      HasDerivAt (physicalKSHeightSlope φ₀ hφ t) (2 * (R r x).re) x := by
    unfold physicalKSHeightSlope
    rw [hrep]
    exact hasDerivAt_twiceRe (hasDerivAt_h2Representative0 (U r) x)
  have hnorm : ‖R r‖ ≤ B := by
    have h := hB (mem_image_of_mem _ ht)
    exact (congrArg (fun p => ‖R p‖)
      (Set.projIcc_of_mem (a := (a : ℝ)) (b := (T : ℝ)) haT htI)) ▸ h
  have hbound (x : ℝ) : ‖2 * (R r x).re‖ ≤ (K : ℝ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans ((BoundedContinuousFunction.norm_coe_le_norm (R r) x).trans
          (hnorm.trans (le_max_right 0 B)))) (by norm_num)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => hbound z)
    convex_univ (mem_univ y) (mem_univ x)

/-- Uniform in time radius gain, with one H² lift of the actual tangent
and one physical background Lipschitz bound on the entire positive tail. -/
theorem IsPhysicalLinearizedHeight.uniform_drift_commutator_on_tail (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    ∃ (Z : C(Icc (δ : ℝ) (T : ℝ), H2)) (K : ℝ≥0),
      (∀ r, h2ToL2 (Z r) = h1D1 (P (includeTimeIntervalFrom δ T r))) ∧
      ∀ (r : Icc (δ : ℝ) (T : ℝ)) (ν : Measure ℝ) [IsProbabilityMeasure ν] {ε : ℝ},
        (∀ᵐ y ∂ν, |y| ≤ ε) →
        let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
        let z := fun x => (h2Representative0 (Z r) x).re
        let C := fun x => ∫ y, (U x - U (x-y)) * z (x-y) ∂ν
        Integrable (fun x => (C x)^2) volume ∧
          (∫ x, (C x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2 := by
  obtain ⟨Z, hZ⟩ := hP.exists_H2_tail φ₀ hφ s T δ hδ P₀ P
  have ha : 0 < (s : ℝ) + (δ : ℝ) := add_pos_of_nonneg_of_pos s.property hδ
  have hab : (s : ℝ) + (δ : ℝ) ≤ (s : ℝ) + (T : ℝ) := add_le_add (le_refl _) hδT
  obtain ⟨K, hK⟩ := physicalKSHeightSlope_uniform_lipschitz φ₀ hφ ha hab
  refine ⟨Z, K, hZ, ?_⟩
  intro r ν _ ε hν
  dsimp only
  let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
  let z := fun x => (h2Representative0 (Z r) x).re
  have hU : LipschitzWith K U := hK _ ⟨add_le_add (le_refl _) r.property.1,
    add_le_add (le_refl _) r.property.2⟩
  have hc : Continuous z := Complex.continuous_re.comp (h2Representative0 (Z r)).continuous
  have hz₂ : Integrable (fun x => (z x)^2) volume := by
    apply ((Lp.memLp (h2ToL2 (Z r))).norm.integrable_sq).mono'
      (hc.pow 2).aestronglyMeasurable
    filter_upwards [h2Representative0_ae (Z r)] with x hx
    change ‖(z x)^2‖ ≤ ‖(h2ToL2 (Z r)) x‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (z x)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (Complex.abs_re_le_norm _).trans_eq (congrArg norm hx)
  exact real_drift_average_commutator_l2 ν hν U z hU hc.measurable hz₂


end KS.Stability
