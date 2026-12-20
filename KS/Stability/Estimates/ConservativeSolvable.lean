import KS.Stability.Estimates.ConservativePaste

open scoped NNReal
namespace KS.Stability

def SlopeSolvable {T : ℝ≥0} (u : Trajectory T) : Prop :=
  ∀ (f : L2), star f = f → ∃ z : Trajectory T, RealTrajectory T z ∧ z = slopeMap T u f z ∧
    ∀ v, v = slopeMap T u f v → v = z

theorem slope_solvable_short {T : ℝ≥0} (u : Trajectory T) (hu : RealTrajectory T u)
    (hsmall : 2*duhamelBound 0 T*‖u‖ ≤ 1/2) : SlopeSolvable u := by
  intro f hf
  obtain ⟨z,hr,hz⟩ := exists_real_linearizedSlope_mild T u hu f hf hsmall
  exact ⟨z,hr,hz,fun v hv => linearizedSlope_mild_unique T u v z f hsmall hv hz⟩

theorem slope_solvable_join (a b : ℝ≥0) (u : Trajectory (a+b))
    (h₀ : SlopeSolvable (prefixRestrict (le_add_of_nonneg_right (zero_le : 0 ≤ b)) u))
    (h₁ : SlopeSolvable (shiftTrajectory (le_refl (a+b)) u)) : SlopeSolvable u := by
  intro f hf
  let ha : a ≤ a+b := le_add_of_nonneg_right (zero_le : 0 ≤ b)
  let h := le_refl (a+b)
  obtain ⟨z₀,hr₀,hz₀,uniq₀⟩ := h₀ f hf
  obtain ⟨z₁,hr₁,hz₁,uniq₁⟩ := h₁ (z₀ (terminalTime a)) (hr₀ _)
  obtain ⟨Z,hZ,pZ,sZ,hr⟩ := slope_paste a b u f z₀ z₁ hz₀ hz₁
  refine ⟨Z,hr hr₀ hr₁,hZ,?_⟩
  intro v hv
  have p := congrArg (prefixRestrict ha) hv
  rw [slope_map_prefix] at p
  have hp := uniq₀ _ p
  have hstart : v (shiftTime h (initialTime b)) = z₀ (terminalTime a) := by
    rw [show shiftTime h (initialTime b) = prefixTime ha (terminalTime a) from Subtype.ext (shiftTime_initial_coe h)]
    exact (congrArg (fun z : Trajectory a => z (terminalTime a)) hp)
  have ss : shiftTrajectory h v = z₁ := by
    apply uniq₁
    apply ContinuousMap.ext
    intro t
    have H := slope_map_shift h u v f t
    rw [← hv,hstart] at H
    exact H
  apply ContinuousMap.ext
  intro t
  by_cases ht : (t : ℝ) ≤ a
  · exact (prefixRestrict_eq_iff ha v Z).mp (hp.trans pZ.symm) t ht
  · have H := congrArg (fun z : Trajectory b => z (tailTime t (not_le.mp ht).le)) (ss.trans sZ.symm)
    simpa only [shiftTrajectory_apply,shiftTime_tailTime] using H

end KS.Stability