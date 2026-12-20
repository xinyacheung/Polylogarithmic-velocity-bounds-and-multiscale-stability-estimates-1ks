import KS.Stability.Clamped.PhysicalSubwindowBound
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem clamped_physical_right_trace (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) (a : ℝ) (ha : 0≤a) (ht : a<T.val) :
    ContinuousWithinAt (fun r : ℝ => W.path (projIcc 0 T.val T.property r)) (Ioi a) a := by
  let D : ℝ≥0 := ⟨T.val-a,sub_nonneg.mpr ht.le⟩
  have hD : a+D.val ≤ T.val := by dsimp [D]; linarith
  let j := windowInclusion a ha hD
  obtain ⟨_,c,hc⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  let k : C(TimeInterval T,ℝ) := ⟨fun t => e/(2*d t),
    continuous_const.div (continuous_const.mul d.continuous) (fun t => mul_ne_zero (by norm_num) (hd t).ne')⟩
  have cap (t : TimeInterval D) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      deriv (physicalKSHeightSlope φ hφ (s+a+t.val)) (l (j t)+d (j t)*y) ≤ ‖c‖+‖k‖ := by
    have H := (hc (j t) ⟨y,hy⟩).2
    have C := ((c (j t)).norm_coe_le_norm ⟨y,hy⟩).trans (c.norm_coe_le_norm (j t))
    have K := k.norm_coe_le_norm (j t)
    have h₁ := (le_abs_self _).trans C
    have h₂ := (le_abs_self _).trans K
    change e/(2*d (j t)) ≤ ‖k‖ at h₂
    change c (j t) ⟨y,hy⟩ = deriv (physicalKSHeightSlope φ hφ (s+(a+t.val))) _-_ at H
    rw [add_assoc s a t.val]
    linarith only [H,h₁,h₂]
  have C := (physical_clamped_subwindow_bound φ hφ s hs l d hd v e M f W a ha hD _ cap).1
  let g := fun r : ℝ => projIcc 0 D.val D.property (r-a)
  have g0 : g a=⟨0,le_rfl,D.property⟩ := by unfold g; rw [sub_self]; exact projIcc_of_mem D.property ⟨le_rfl,D.property⟩
  have hg : Continuous g := continuous_projIcc.comp (continuous_id.sub continuous_const)
  have C' : ContinuousAt (fun r => W.path (j (g r))) a := by
    apply ContinuousAt.comp (g := fun t => W.path (j t))
    · rw [g0]; exact C
    · exact hg.continuousAt
  have eqn (r : ℝ) (hr : r ∈ Icc a T.val) : projIcc 0 T.val T.property r=j (g r) := by
    have h : r-a ∈ Icc (0:ℝ) D.val := ⟨sub_nonneg.mpr hr.1,sub_le_sub_right hr.2 _⟩
    rw [projIcc_of_mem T.property ⟨ha.trans hr.1,hr.2⟩]
    apply Subtype.ext
    change r=a+(projIcc 0 D.val D.property (r-a)).val
    rw [projIcc_of_mem D.property h]; dsimp; ring
  apply C'.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a),
      (eventually_lt_nhds ht).filter_mono (nhdsWithin_le_nhds (s := Ioi a))] with r hr hrt
    exact congrArg W.path (eqn r ⟨hr.le,hrt.le⟩)
  · exact congrArg W.path (eqn a ⟨le_rfl,ht.le⟩)
end KS.Stability