import KS.Stability.Clamped.ReverseGreen
import KS.Stability.Clamped.GreenRestart
import KS.Stability.Clamped.GreenUnique
import KS.Stability.Clamped.PhysicalGreenTrace

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T D : ℝ≥0}

/-- An age restart at a is the ORIGINAL physical early window [0,T-a]. -/
theorem reverse_window_identity (a : ℝ) (ha : 0≤a) (hD : a+D.val=T.val)
    (t : TimeInterval D) :
    windowInclusion (T := T) 0 le_rfl (by linarith : 0+D.val≤T.val)
      (timeReverse D t) =
    timeReverse T (windowInclusion a ha hD.le t) := by
  apply Subtype.ext
  change 0+(D.val-t.val)=T.val-(a+t.val)
  linarith

theorem reverse_clamped_restart
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M M' : ℝ) (g : CellL2)
    (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (a : ℝ) (ha : 0≤a) (hD : a+D.val=T.val) :
    let j := windowInclusion a ha hD.le
    let i := windowInclusion (T := T) 0 le_rfl (by linarith : 0+D.val≤T.val)
    ∀ V : ReverseClampedEvolution φ hφ s (l.comp i) (d.comp i) v e M'
      (W.agePath (j ⟨0,le_rfl,D.property⟩)), V.agePath=fun t => W.agePath (j t) := by
  intro j i V
  obtain ⟨b,c,hc⟩ := reverse_lower_coefficients φ hφ s hs l d hd v e
  have he (t : TimeInterval D) : i (timeReverse D t)=timeReverse T (j t) :=
    reverse_window_identity a ha hD t
  have hv (t : TimeInterval D) : (timeReverse D t).val=(timeReverse T (j t)).val := by
    have H := congrArg Subtype.val (he t)
    change 0+(timeReverse D t).val=_ at H
    simpa only [zero_add] using H
  have hc' (t : TimeInterval D) (y : Icc (0:ℝ) 1) :
      (b.comp j) t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse D t).val)
        ((l.comp i) (timeReverse D t)+(d.comp i) (timeReverse D t)*y.val))/(d.comp i) (timeReverse D t) ∧
      (c.comp j) t y=e/(2*(d.comp i) (timeReverse D t)) := by
    simp only [ContinuousMap.comp_apply,he t,hv t]
    exact hc (j t) y
  have parent := reverse_green_trace φ hφ s l d hd v e M g W b c hc
  have hh := green_trace_restart a ha hD.le parent
  have child := reverse_green_trace φ hφ s (l.comp i) (d.comp i) (fun t => hd (i t))
    v e M' _ V (b.comp j) (c.comp j) hc'
  have hdEq : (d.comp i).comp (timeReverse D)=(d.comp (timeReverse T)).comp j := by
    ext t
    exact congrArg d (he t)
  apply green_unique_trace ((d.comp i).comp (timeReverse D))
    (fun t => hd (i (timeReverse D t))) (b.comp j) (c.comp j) child
  convert hh using 1
  apply ContinuousMap.ext
  intro t
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousMap.comp_apply]
  change greenGenerator ((d.comp i).comp (timeReverse D)) _ (b.comp j) (c.comp j) t z =
    greenGenerator (d.comp (timeReverse T)) _ b c (j t) z
  simp only [greenGenerator,greenLower,ContinuousMap.coe_mk,ContinuousMap.comp_apply,he t]

end KS.Stability


