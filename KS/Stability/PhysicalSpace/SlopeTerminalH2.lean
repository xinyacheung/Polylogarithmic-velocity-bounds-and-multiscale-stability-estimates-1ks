import KS.Stability.PhysicalSpace.SlopeTerminalMixedH2
open Set MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- The conservative H² output belongs to the same actual L² trajectory,
including when the incoming L² datum has no L² primitive. -/
theorem slope_terminal_H2 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (hT : 0 < T) (f : realL2Space) (k : ℝ) (hk : 1 ≤ k)
    (hcap : ∀ r ∈ Icc (s:ℝ) ((s:ℝ)+T.val), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3) :
    let t := T.val
    ∃ Z : H2, h2ToL2 Z = slopeU φ hφ s T f (terminalTime T) ∧ h2N2 Z ≤
      ((Real.exp ((1/4:ℝ)*t)+2*Real.exp ((1/2:ℝ)*t)*t^(-(1/2:ℝ)))+
       Real.exp ((1/2:ℝ)*t)*k^3*((8/3:ℝ)*t^(3/4:ℝ)+32*t^(1/4:ℝ))*Real.exp (29*k^4*t))*‖f‖ := by
  intro t
  let z := slopeU φ hφ s T f
  let u := shiftedKSHeightSlope φ hφ s T
  let v := terminalTime T
  let A := evolutionL2ToH2 0 T hT f.val
  let B := linearizedSlopeDuhamelH2 T u z v
  have hz : z = slopeMap T u f.val z := (((conservative_operator φ hφ s T).choose_spec f).2 z).mpr rfl
  have hZ : ‖z‖ ≤ Real.exp (29*k^4*t)*‖f‖ := by
    apply (ContinuousMap.norm_le z (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr
    intro a
    refine (unweighted_slope_propagation φ hφ s T hs f a k hk (fun r hr => hcap r
      ⟨hr.1,hr.2.trans (add_le_add_right a.property.2 _)⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left a.property.2 (by positivity))) (norm_nonneg _)
  have ha := h2N2_evolutionL2ToH2_le 0 T hT f.val
  simp only [sub_zero] at ha
  have hb := slope_terminal_mixed_H2 φ hφ s T hs z v hT (k^3) (fun a =>
    hcap _ ⟨le_add_of_nonneg_right a.property.1,add_le_add_right a.property.2 _⟩)
  have hsub : h2N2 (A-B) ≤ h2N2 A+h2N2 B := by simp only [h2N2,map_sub]; exact norm_sub_le .. 
  refine ⟨A-B,?_,hsub.trans ((add_le_add ha hb).trans ?_)⟩
  · rw [map_sub,h2ToL2_evolutionL2ToH2,h2ToL2_linearizedSlopeDuhamelH2]
    exact (congrArg (fun Z : Trajectory T => Z v) hz).symm
  · let Q := Real.exp ((1/2:ℝ)*t)*k^3*((8/3:ℝ)*t^(3/4:ℝ)+32*t^(1/4:ℝ))
    have hQ : 0 ≤ Q := by dsimp [Q,t]; positivity
    have H := mul_le_mul_of_nonneg_left hZ hQ
    change (Real.exp ((1/4:ℝ)*t)+2*Real.exp ((1/2:ℝ)*t)*t^(-(1/2:ℝ)))*‖f.val‖+
      Real.exp ((1/2:ℝ)*t)*(k^3*‖z‖)*((8/3:ℝ)*t^(3/4:ℝ)+32*t^(1/4:ℝ)) ≤ _
    change _ ≤ (_+Q*Real.exp (29*k^4*t))*‖f.val‖
    change Q*‖z‖ ≤ Q*(Real.exp (29*k^4*t)*‖f.val‖) at H
    dsimp only [Q] at H ⊢
    linarith only [H]

end KS.Stability
