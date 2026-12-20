import KS.Stability.Estimates.ConservativeRestart

open scoped NNReal
namespace KS.Stability

theorem slope_map_initial (T : ℝ≥0) (u z : Trajectory T) (f : L2) :
    slopeMap T u f z (initialTime T) = f := by
  change linearTrajectory 0 T f (initialTime T) -
    (duhamel 0 T u z (initialTime T) + duhamel 0 T z u (initialTime T)) = f
  simp only [linearTrajectory_initial,duhamel_initial,add_zero,sub_zero]

theorem slope_paste (a b : ℝ≥0) (u : Trajectory (a+b)) (f : L2)
    (z₀ : Trajectory a) (z₁ : Trajectory b)
    (h₀ : z₀ = slopeMap a (prefixRestrict (le_add_of_nonneg_right (zero_le : 0 ≤ b)) u) f z₀)
    (h₁ : z₁ = slopeMap b (shiftTrajectory (le_refl (a+b)) u) (z₀ (terminalTime a)) z₁) :
    ∃ Z : Trajectory (a+b), Z = slopeMap (a+b) u f Z ∧
      prefixRestrict (le_add_of_nonneg_right (zero_le : 0 ≤ b)) Z = z₀ ∧ shiftTrajectory (le_refl (a+b)) Z = z₁ ∧
      (RealTrajectory a z₀ → RealTrajectory b z₁ → RealTrajectory (a+b) Z) := by
  have hm : z₁ (initialTime b) = z₀ (terminalTime a) :=
    (congrArg (fun z : Trajectory b => z (initialTime b)) h₁).trans (slope_map_initial ..)
  let Z := pasteTrajectory a b z₀ z₁ hm
  let M := slopeMap (a+b) u f Z
  have hp : prefixRestrict (le_add_of_nonneg_right (zero_le : 0 ≤ b)) Z = z₀ := pasteTrajectory_prefix .. 
  have hs : shiftTrajectory (le_refl (a+b)) Z = z₁ := pasteTrajectory_shift ..
  have hPM : prefixRestrict (le_add_of_nonneg_right (zero_le : 0 ≤ b)) M = z₀ := by
    change prefixRestrict _ (slopeMap _ _ _ _) = _
    rw [slope_map_prefix,hp,← h₀]
  have hleft := (prefixRestrict_eq_iff (le_add_of_nonneg_right (zero_le : 0 ≤ b)) Z M).mp (hp.trans hPM.symm)
  have he : M (shiftTime (le_refl (a+b)) (initialTime b)) = z₀ (terminalTime a) :=
    (hleft _ (shiftTime_initial_coe (le_refl (a+b))).le).symm.trans (pasteTrajectory_junction ..)
  have hright (r : TimeInterval b) : M (shiftTime (le_refl (a+b)) r) = z₁ r := by
    change slopeMap _ _ _ _ _ = _
    rw [slope_map_shift (le_refl (a+b)) u Z f r,hs]
    change slopeMap b _ (M _) z₁ r = _
    rw [he]
    exact (congrArg (fun z : Trajectory b => z r) h₁).symm
  refine ⟨Z,?_,hp,hs,?_⟩
  · apply ContinuousMap.ext
    intro t
    by_cases h : (t : ℝ) ≤ a
    · exact hleft t h
    · let r := tailTime t (not_le.mp h).le
      have hh := (congrArg (fun z : Trajectory b => z r) hs).trans (hright r).symm
      simpa only [shiftTrajectory_apply,r,shiftTime_tailTime] using hh
  · exact real_pasteTrajectory a b z₀ z₁ hm

end KS.Stability