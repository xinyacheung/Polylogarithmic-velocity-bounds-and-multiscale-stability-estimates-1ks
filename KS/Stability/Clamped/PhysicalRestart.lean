import KS.Stability.Clamped.GreenRestart
import KS.Stability.Clamped.PhysicalGreenTrace
import KS.Stability.Clamped.GreenUnique
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability
variable {T D : ℝ≥0}

/-- Restricting one physical clamped path to an interior time window produces the
same path as starting the clamped problem anew from its actual trace. -/
theorem physical_clamped_restart (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M M' : ℝ) (f : CellL2) (W : ClampedEvolution φ hφ s l d v e M f)
    (a : ℝ) (ha : 0 ≤ a) (hD : a+D.val ≤ T.val) :
    let j := windowInclusion a ha hD
    ∀ V : ClampedEvolution φ hφ (s+a) (l.comp j) (d.comp j) v e M'
      (W.path (j ⟨0,le_rfl,D.property⟩)), V.path = fun t => W.path (j t) := by
  intro j V
  obtain ⟨b,c,hc⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  have hc' (t : TimeInterval D) (y : Icc (0:ℝ) 1) :
      (b.comp j) t y = -(v+e*y.val-physicalKSHeightSlope φ hφ (s+a+t.val)
        ((l.comp j) t+(d.comp j) t*y.val))/(d.comp j) t ∧
      (c.comp j) t y = deriv (physicalKSHeightSlope φ hφ (s+a+t.val))
        ((l.comp j) t+(d.comp j) t*y.val)-e/(2*(d.comp j) t) := by
    rw [add_assoc s a t.val]
    exact hc (j t) y
  have parent := physical_green_trace φ hφ s l d hd v e M f W b c hc
  have hh := green_trace_restart a ha hD parent
  have child := physical_green_trace φ hφ (s+a) (l.comp j) (d.comp j) (fun t => hd (j t)) v e M' _ V
    (b.comp j) (c.comp j) hc'
  apply green_unique_trace (d.comp j) (fun t => hd (j t)) (b.comp j) (c.comp j) child
  exact hh
end KS.Stability