import KS.Stability.Clamped.ReverseRestart

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T D : ℝ≥0}

/-- Genuine reverse evolution on the earlier physical subwindow, with its
actual terminal slice. The finite slope cap is used only for construction. -/
theorem reverse_clamped_subwindow_bound
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2)
    (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (a : ℝ) (ha : 0≤a) (hD : a+D.val=T.val) (N : ℝ)
    (hN : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ N) :
    let j := windowInclusion a ha hD.le
    ContinuousAt (fun t => W.agePath (j t)) ⟨0,le_rfl,D.property⟩ ∧
      ∀ t : TimeInterval D,‖W.agePath (j t)‖ ≤ Real.sqrt
        (Real.exp ((1+N)*t.val)*‖W.agePath (j ⟨0,le_rfl,D.property⟩)‖^2) := by
  intro j
  let i := windowInclusion (T := T) 0 le_rfl (by linarith : 0+D.val≤T.val)
  have cap (t : TimeInterval D) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) ((l.comp i) t+(d.comp i) t*y)≤N := by
    have H := hN (i t) y hy
    change deriv (physicalKSHeightSlope φ hφ (s+(0+t.val))) _≤N at H
    simpa only [zero_add,ContinuousMap.comp_apply] using H
  obtain ⟨V⟩ := reverse_clamped_energy_solution φ hφ s hs (l.comp i) (d.comp i)
    (fun t => hd (i t)) v e N cap (W.agePath (j ⟨0,le_rfl,D.property⟩))
  have eqn := reverse_clamped_restart φ hφ s hs l d hd v e M N g W a ha hD V
  exact ⟨eqn ▸ V.terminalContinuous,fun t => by simpa only [eqn] using V.bound t⟩

/-- Every actual positive age (and age zero) has a strong right trace.
This is proved by a genuine reverse restart, not by formal transposition of
a terminal-time operator. The original background is never time-reversed as KS. -/
theorem reverse_age_right_trace
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2)
    (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (a : ℝ) (ha : 0≤a) (ht : a<T.val) :
    ContinuousWithinAt (fun r : ℝ => W.agePath (projIcc 0 T.val T.property r)) (Ioi a) a := by
  let D : ℝ≥0 := ⟨T.val-a,sub_nonneg.mpr ht.le⟩
  have hD : a+D.val=T.val := by dsimp [D]; ring
  let j := windowInclusion a ha hD.le
  obtain ⟨_,c,hc⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  let k : C(TimeInterval T,ℝ) := ⟨fun t => e/(2*d t),
    continuous_const.div (continuous_const.mul d.continuous)
      (fun t => mul_ne_zero (by norm_num) (hd t).ne')⟩
  have cap (t : TimeInterval T) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y)≤‖c‖+‖k‖ := by
    have H := (hc t ⟨y,hy⟩).2
    have C := ((c t).norm_coe_le_norm ⟨y,hy⟩).trans (c.norm_coe_le_norm t)
    have K := k.norm_coe_le_norm t
    have h₁ := (le_abs_self _).trans C
    have h₂ := (le_abs_self _).trans K
    change e/(2*d t)≤‖k‖ at h₂
    linarith only [H,h₁,h₂]
  have C := (reverse_clamped_subwindow_bound φ hφ s hs l d hd v e M g W a ha hD _ cap).1
  let k₀ := fun r : ℝ => projIcc 0 D.val D.property (r-a)
  have k0 : k₀ a=⟨0,le_rfl,D.property⟩ := by
    unfold k₀; rw [sub_self]; exact projIcc_of_mem D.property ⟨le_rfl,D.property⟩
  have hk : Continuous k₀ := continuous_projIcc.comp (continuous_id.sub continuous_const)
  have C' : ContinuousAt (fun r => W.agePath (j (k₀ r))) a := by
    apply ContinuousAt.comp (g := fun t => W.agePath (j t))
    · rw [k0]; exact C
    · exact hk.continuousAt
  have eqn (r : ℝ) (hr : r ∈ Icc a T.val) : projIcc 0 T.val T.property r=j (k₀ r) := by
    have h : r-a ∈ Icc (0:ℝ) D.val := ⟨sub_nonneg.mpr hr.1,sub_le_sub_right hr.2 _⟩
    rw [projIcc_of_mem T.property ⟨ha.trans hr.1,hr.2⟩]
    apply Subtype.ext
    change r=a+(projIcc 0 D.val D.property (r-a)).val
    rw [projIcc_of_mem D.property h]; dsimp; ring
  apply C'.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a),
      (eventually_lt_nhds ht).filter_mono (nhdsWithin_le_nhds (s := Ioi a))] with r hr hrt
    exact congrArg W.agePath (eqn r ⟨hr.le,hrt.le⟩)
  · exact congrArg W.agePath (eqn a ⟨le_rfl,ht.le⟩)

end KS.Stability

