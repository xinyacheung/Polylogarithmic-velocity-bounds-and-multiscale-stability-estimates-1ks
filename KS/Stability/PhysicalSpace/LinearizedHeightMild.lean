import KS.Regularity.HeightClassical

open MeasureTheory Filter SchwartzMap LineDeriv
open scoped NNReal Topology

namespace KS.Stability

/-- Slope of the actual W34 half-height on a shifted physical window. -/
noncomputable def shiftedKSHeightSlope (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) : Trajectory T :=
  ⟨fun t => h1D1 (globalHeight φ₀ hφ (s + timeNNReal t)),
    h1D1.continuous.comp ((globalHeight φ₀ hφ).continuous.comp
      (continuous_const.add (continuous_timeNNReal T)))⟩

theorem real_shiftedKSHeightSlope (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) :
    RealTrajectory T (shiftedKSHeightSlope φ₀ hφ s T) :=
  fun t => h1D1_star_fixed _ (globalHeight_real φ₀ hφ (s + timeNNReal t))

/-- The conservative linearization on slope trajectories uses the two mixed Duhamel terms. -/
noncomputable def linearizedSlopeDuhamel (T : ℝ≥0) (u : Trajectory T) :
    Trajectory T →L[ℂ] Trajectory T :=
  duhamel 0 T u + (duhamel 0 T).flip u

theorem norm_linearizedSlopeDuhamel (T : ℝ≥0) (u z : Trajectory T) :
    ‖linearizedSlopeDuhamel T u z‖ ≤ (2 * duhamelBound 0 T * ‖u‖) * ‖z‖ := by
  change ‖duhamel 0 T u z + duhamel 0 T z u‖ ≤ _
  exact (norm_add_le ..).trans (by nlinarith only [norm_duhamel_le 0 T u z, norm_duhamel_le 0 T z u])

theorem exists_real_linearizedSlope_mild (T : ℝ≥0) (u : Trajectory T)
    (hu : RealTrajectory T u) (f : L2) (hf : star f = f)
    (hsmall : 2 * duhamelBound 0 T * ‖u‖ ≤ 1 / 2) :
    ∃ z : Trajectory T, RealTrajectory T z ∧
      z = linearTrajectory 0 T f - linearizedSlopeDuhamel T u z := by
  let L := linearizedSlopeDuhamel T u
  let F : Trajectory T → Trajectory T := fun z => linearTrajectory 0 T f - L z
  have hL : LipschitzWith (1 / 2 : ℝ≥0) F := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : F y - F z = -(L (y - z)) := by
      dsimp [F]
      rw [map_sub]
      abel
    rw [hdiff, norm_neg]
    exact (norm_linearizedSlopeDuhamel T u (y - z)).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hcon : ContractingWith (1 / 2 : ℝ≥0) F := ⟨by norm_num, hL⟩
  let z := hcon.fixedPoint
  let S := {v : Trajectory T | RealTrajectory T v}
  have hmaps : Set.MapsTo F S S := by
    intro v hv t
    change star (linearTrajectory 0 T f t - ((duhamel 0 T u v) t + (duhamel 0 T v u) t)) = _
    rw [← conjugationL2_apply, map_sub, map_add]
    simp only [conjugationL2_apply, real_linearTrajectory 0 T f hf t,
      real_duhamel 0 T u v hu hv t, real_duhamel 0 T v u hv hu t]
    rfl
  have hz : RealTrajectory T z :=
    (isClosed_realTrajectory T).mem_of_tendsto
      (hcon.tendsto_iterate_fixedPoint (0 : Trajectory T))
      (Eventually.of_forall fun n => hmaps.iterate n (real_zeroTrajectory T))
  exact ⟨z, hz, hcon.fixedPoint_isFixedPt.symm⟩

/-- Polarized zero-order Duhamel term, so its derivative is exactly the two mixed slope terms. -/
noncomputable def linearizedHeightDuhamel (T : ℝ≥0) (u z : Trajectory T) : Trajectory T :=
  heightDuhamelTrajectory T (u + z) - heightDuhamelTrajectory T u - heightDuhamelTrajectory T z

theorem distribution_derivative_linearizedHeightDuhamel (T : ℝ≥0) (u z : Trajectory T)
    (t : TimeInterval T) :
    ∂_{(1 : ℝ)} (linearizedHeightDuhamel T u z t : 𝓢'(ℝ, ℂ)) =
      (linearizedSlopeDuhamel T u z t : 𝓢'(ℝ, ℂ)) := by
  let ι := Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2
  let D := lineDerivOpCLM ℂ (𝓢'(ℝ, ℂ)) (1 : ℝ)
  change D (ι ((heightDuhamelTrajectory T (u + z) t - heightDuhamelTrajectory T u t) -
    heightDuhamelTrajectory T z t)) = ι (linearizedSlopeDuhamel T u z t)
  rw [ι.map_sub, ι.map_sub, D.map_sub, D.map_sub]
  change ∂_{(1 : ℝ)} (heightDuhamelValue T (u + z) t : 𝓢'(ℝ, ℂ)) -
    ∂_{(1 : ℝ)} (heightDuhamelValue T u t : 𝓢'(ℝ, ℂ)) -
    ∂_{(1 : ℝ)} (heightDuhamelValue T z t : 𝓢'(ℝ, ℂ)) = _
  rw [distribution_derivative_heightDuhamelValue, distribution_derivative_heightDuhamelValue,
    distribution_derivative_heightDuhamelValue]
  have hEq : duhamel 0 T (u + z) (u + z) =
      duhamel 0 T u u + duhamel 0 T u z + (duhamel 0 T z u + duhamel 0 T z z) := by
    simp only [map_add, _root_.add_apply]
    abel
  have ht := congrArg (fun f : Trajectory T => f t) hEq
  simp only [ContinuousMap.add_apply, duhamel_apply, duhamelTrajectory_apply] at ht
  change ι (duhamelValue 0 T (u + z) (u + z) t) - ι (duhamelValue 0 T u u t) -
    ι (duhamelValue 0 T z z t) = ι (duhamelValue 0 T u z t + duhamelValue 0 T z u t)
  rw [ht]
  simp only [map_add]
  abel

/-- The genuine H¹ primitive and its slope on the same short window. -/
theorem exists_real_linearizedHeight_mild (T : ℝ≥0) (u : Trajectory T)
    (hu : RealTrajectory T u) (P₀ : H1) (hP₀ : star (h1ToL2 P₀) = h1ToL2 P₀)
    (hsmall : 2 * duhamelBound 0 T * ‖u‖ ≤ 1 / 2) :
    ∃ z : Trajectory T, RealTrajectory T z ∧
      z = linearTrajectory 0 T (h1D1 P₀) - linearizedSlopeDuhamel T u z ∧
      ∃ P : C(TimeInterval T, H1), P (initialTime T) = P₀ ∧
        (∀ t, h1D1 (P t) = z t) ∧
        (∀ t, h1ToL2 (P t) = (linearTrajectory 0 T (h1ToL2 P₀) - linearizedHeightDuhamel T u z) t) ∧
        ∀ t, star (h1ToL2 (P t)) = h1ToL2 (P t) := by
  obtain ⟨z, hz, hzs⟩ := exists_real_linearizedSlope_mild T u hu (h1D1 P₀)
    (h1D1_star_fixed P₀ hP₀) hsmall
  let W := linearTrajectory 0 T (h1ToL2 P₀) - linearizedHeightDuhamel T u z
  let P := h1LiftContinuousMap W z
  have hw (t : TimeInterval T) :
      ∂_{(1 : ℝ)} (W t : 𝓢'(ℝ, ℂ)) = (z t : 𝓢'(ℝ, ℂ)) := by
    let ι := Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2
    let D := lineDerivOpCLM ℂ (𝓢'(ℝ, ℂ)) (1 : ℝ)
    have hlin := distribution_derivative_evolution_h1 P₀ (timeNNReal t)
    have hnon := distribution_derivative_linearizedHeightDuhamel T u z t
    have hzt := congrArg (fun z : Trajectory T => z t) hzs
    change D (ι (evolution 0 (timeNNReal t) (h1ToL2 P₀) -
      linearizedHeightDuhamel T u z t)) = ι (z t)
    rw [ι.map_sub, D.map_sub]
    change ∂_{(1 : ℝ)} (evolution 0 (timeNNReal t) (h1ToL2 P₀) : 𝓢'(ℝ, ℂ)) -
      ∂_{(1 : ℝ)} (linearizedHeightDuhamel T u z t : 𝓢'(ℝ, ℂ)) = _
    rw [hlin, hnon]
    change ι (evolution 0 (timeNNReal t) (h1D1 P₀)) - ι (linearizedSlopeDuhamel T u z t) = _
    rw [← ι.map_sub]
    exact congrArg ι hzt.symm
  have hPl (t : TimeInterval T) : h1ToL2 (P t) = W t :=
    h1ToL2_h1LiftContinuousMap W z hw t
  refine ⟨z, hz, hzs, P, ?_, h1D1_h1LiftContinuousMap W z hw, hPl, ?_⟩
  · apply h1ToL2_injective
    rw [hPl]
    simp only [W, ContinuousMap.sub_apply, linearTrajectory_initial, linearizedHeightDuhamel,
      heightDuhamelTrajectory_apply, heightDuhamelValue_initial, sub_zero]
  · intro t
    rw [hPl]
    have hplus : RealTrajectory T (u + z) := fun t => by
      change star (u t + z t) = u t + z t
      rw [← conjugationL2_apply, map_add]
      simp only [conjugationL2_apply, hu t, hz t]
    change star ((linearTrajectory 0 T (h1ToL2 P₀)) t -
      ((heightDuhamelTrajectory T (u + z)) t - (heightDuhamelTrajectory T u) t -
        (heightDuhamelTrajectory T z) t)) = _
    rw [← conjugationL2_apply, map_sub, map_sub, map_sub]
    simp only [conjugationL2_apply, real_linearTrajectory 0 T (h1ToL2 P₀) hP₀ t,
      real_heightDuhamelTrajectory T (u + z) hplus t, real_heightDuhamelTrajectory T u hu t,
      real_heightDuhamelTrajectory T z hz t]
    rfl

/-- A positive admissible time step chosen from the actual background before the primitive datum. -/
theorem exists_shiftedKSHeightSlope_short_step (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s : ℝ≥0) :
    ∃ T : ℝ≥0, 0 < T ∧ T ≤ 1 ∧
      2 * duhamelBound 0 T * ‖shiftedKSHeightSlope φ₀ hφ s T‖ ≤ 1 / 2 := by
  let B : ℝ≥0 := ⟨Real.exp ((1 / 4 : ℝ) * ((s + 1 : ℝ≥0) : ℝ)) * ‖h1D1 φ₀‖, by positivity⟩
  obtain ⟨T, hT, hT₁, hsmall⟩ := exists_localTime 0 B
  have hnorm : ‖shiftedKSHeightSlope φ₀ hφ s T‖ ≤ (B : ℝ) := by
    apply ((shiftedKSHeightSlope φ₀ hφ s T).norm_le_of_nonempty).2
    intro t
    have htt : timeNNReal t ≤ 1 := t.property.2.trans hT₁
    exact norm_h1D1_globalHeight_le_exp_of_le φ₀ hφ (s + 1) (s + timeNNReal t)
      (add_le_add le_rfl htt)
  have hRad : (B : ℝ) ≤ localRadius 0 B := by
    unfold localRadius
    have he := Real.one_le_exp (abs_nonneg ((1 : ℝ) / 4 - 0))
    calc
      (B : ℝ) ≤ (B : ℝ) + 1 := by linarith
      _ = 1 * ((B : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)
  have h := mul_le_mul_of_nonneg_left (hnorm.trans hRad) (duhamelBound_nonneg 0 T)
  refine ⟨T, hT, hT₁, ?_⟩
  linarith only [h, hsmall]

/-- Short real H¹ primitive propagation along the actual shifted KS background. -/
theorem exists_actualKS_linearizedHeight_mild_short (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s : ℝ≥0) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ (P₀ : H1), star (h1ToL2 P₀) = h1ToL2 P₀ →
      let u := shiftedKSHeightSlope φ₀ hφ s T
      ∃ (z : Trajectory T) (P : C(TimeInterval T, H1)), RealTrajectory T z ∧
        z = linearTrajectory 0 T (h1D1 P₀) - linearizedSlopeDuhamel T u z ∧
        P (initialTime T) = P₀ ∧ (∀ t, h1D1 (P t) = z t) ∧
        (∀ t, h1ToL2 (P t) = (linearTrajectory 0 T (h1ToL2 P₀) - linearizedHeightDuhamel T u z) t) ∧
        ∀ t, star (h1ToL2 (P t)) = h1ToL2 (P t) := by
  obtain ⟨T, hT, _, hs⟩ := exists_shiftedKSHeightSlope_short_step φ₀ hφ s
  refine ⟨T, hT, fun P₀ hP₀ => ?_⟩
  obtain ⟨z, hz, hm, P, hPinit, hdz, hl, hr⟩ := exists_real_linearizedHeight_mild T _
    (real_shiftedKSHeightSlope φ₀ hφ s T) P₀ hP₀ hs
  exact ⟨z, P, hz, hm, hPinit, hdz, hl, hr⟩

end KS.Stability
