import KS.Stability.Estimates.PairTangentError
open scoped NNReal
namespace KS.Stability

/-- Finite-time quadratic remainder on the fixed physical background. Its
constant serves only to identify the derivative and may depend on the window. -/
theorem pair_tangent_grid (T : ℝ≥0) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution 0 T f u) (δ : ℝ≥0) (hδ : 0 < δ)
    (hsmall : ∀ (a b : ℝ≥0) (hab : a+b ≤ T), b ≤ δ →
      2*duhamelBound 0 b*‖shiftTrajectory hab u‖ ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : L2) (v z : Trajectory T),
      IsWeightedMildSolution 0 T g v → z = slopeMap T u (g-f) z →
      ‖v-u-z‖ ≤ C*‖v-u‖^2 := by
  let G := continuationGrid T δ
  have H (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : L2) (v z : Trajectory T),
      IsWeightedMildSolution 0 T g v → z = slopeMap T u (g-f) z →
      ∀ t : TimeInterval T, t.val ≤ (G n:ℝ) → ‖v t-u t-z t‖ ≤ C*‖v-u‖^2 := by
    induction n with
    | zero =>
      refine ⟨0,le_rfl,?_⟩
      intro g v z hv hz t ht
      change t.val ≤ (continuationGrid T δ 0 : ℝ) at ht
      rw [continuationGrid_zero] at ht
      have he : t=initialTime T := Subtype.ext (le_antisymm ht t.property.1)
      have hz₀ := DFunLike.congr_fun hz (initialTime T)
      change z (initialTime T)=linearTrajectory 0 T (g-f) (initialTime T) -
        (duhamel 0 T u z (initialTime T)+duhamel 0 T z u (initialTime T)) at hz₀
      simp only [linearTrajectory_initial,duhamel_initial,add_zero,sub_zero] at hz₀
      simp [he,hu.initial 0 T f u,hv.initial 0 T g v,hz₀]
    | succ n ih =>
      obtain ⟨C,hC,H⟩ := ih
      let a := G n
      let b := continuationStep T δ n
      have he : a+b=G (n+1) := continuationGrid_add_step T δ n
      have hab : a+b ≤ T := he.trans_le (continuationGrid_le T δ _)
      let E := linearTrajectoryBound 0 b
      let D := duhamelBound 0 b
      have hE : 0 ≤ E := Real.exp_nonneg _
      have hD : 0 ≤ D := duhamelBound_nonneg 0 b
      let K := 2*(E*C+D)
      have hK : 0 ≤ K := by dsimp [K]; positivity
      refine ⟨C+K,add_nonneg hC hK,?_⟩
      intro g v z hv hz t ht
      by_cases hta : t.val ≤ a.val
      · exact (H g v z hv hz t hta).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (sq_nonneg _))
      let t₀ := shiftTime hab (initialTime b)
      have h₀ := H g v z hv hz t₀ (shiftTime_initial_coe hab).le
      let us := shiftTrajectory hab u
      let vs := shiftTrajectory hab v
      let zs := shiftTrajectory hab z
      have hzs : zs=slopeMap b us (z t₀) zs := by
        apply ContinuousMap.ext
        intro r
        have h := slope_map_shift hab u z (g-f) r
        rwa [← hz] at h
      have Hs := pair_tangent_short b (u t₀) (v t₀) (z t₀) us vs zs
        (hu.shift_zero hab f u) (hv.shift_zero hab g v) hzs (hsmall a b hab (continuationStep_le ..))
      have hdiff : ‖vs-us‖ ≤ ‖v-u‖ := by
        apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
        intro r
        exact norm_trajectory_apply_le T (v-u) _
      have ht' : t.val ≤ a.val+b.val := ht.trans_eq (congrArg NNReal.toReal he).symm
      let r : TimeInterval b := ⟨t.val-a.val,sub_nonneg.mpr (le_of_not_ge hta),(sub_le_iff_le_add).mpr (ht'.trans_eq (add_comm _ _))⟩
      have hr : shiftTime hab r=t := Subtype.ext (by change a.val+(t.val-a.val)=t.val; ring)
      have hval := norm_trajectory_apply_le b (vs-us-zs) r
      change ‖v (shiftTime hab r)-u (shiftTime hab r)-z (shiftTime hab r)‖ ≤ _ at hval
      rw [hr] at hval
      have HB := add_le_add (mul_le_mul_of_nonneg_left h₀ hE) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) hD)
      have H' := Hs.trans (mul_le_mul_of_nonneg_left HB (by norm_num : (0:ℝ) ≤ 2))
      refine hval.trans (H'.trans ?_)
      change 2*(E*(C*‖v-u‖^2)+D*‖v-u‖^2) ≤ (C+2*(E*C+D))*‖v-u‖^2
      nlinarith only [mul_nonneg hC (sq_nonneg ‖v-u‖)]
  obtain ⟨n,hn⟩ := continuationGrid_reaches T δ hδ
  obtain ⟨C,hC,h⟩ := H n
  refine ⟨C,hC,?_⟩
  intro g v z hv hz
  apply (ContinuousMap.norm_le _ (mul_nonneg hC (sq_nonneg _))).mpr
  intro t
  exact h g v z hv hz t (t.property.2.trans_eq (congrArg NNReal.toReal hn).symm)

end KS.Stability