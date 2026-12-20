import KS.Stability.Clamped.PhysicalRestart
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability
variable {T D : ℝ≥0}
theorem physical_clamped_subwindow_bound (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (f : CellL2) (W : ClampedEvolution φ hφ s l d v e M f)
    (a : ℝ) (ha : 0 ≤ a) (hD : a+D.val ≤ T.val) (N : ℝ) :
    let j := windowInclusion a ha hD
    (∀ t : TimeInterval D,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+a+t.val)) (l (j t)+d (j t)*y) ≤ N) →
    ContinuousAt (fun t => W.path (j t)) ⟨0,le_rfl,D.property⟩ ∧
    ∀ t : TimeInterval D,‖W.path (j t)‖ ≤ Real.sqrt (Real.exp ((1+N)*t.val)*
      ‖W.path (j ⟨0,le_rfl,D.property⟩)‖^2) := by
  intro j hN
  obtain ⟨V⟩ := actual_clamped_energy_solution φ hφ (s+a) (add_pos_of_pos_of_nonneg hs ha)
    (l.comp j) (d.comp j) (fun t => hd (j t)) v e N hN (W.path (j ⟨0,le_rfl,D.property⟩))
  have eqn := physical_clamped_restart φ hφ s hs l d hd v e M N f W a ha hD V
  exact ⟨eqn ▸ V.initialContinuous,fun t => by simpa only [eqn] using V.bound t⟩
end KS.Stability