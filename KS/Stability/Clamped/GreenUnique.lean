import KS.Stability.Clamped.GreenDissipation
import KS.Stability.Clamped.GreenUniqueCore
import KS.Stability.Clamped.ZeroEnergy
import KS.Stability.Clamped.ResolventInjective
open Set MeasureTheory
open scoped NNReal InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem green_zero_trace (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (w : TimeInterval T → CellL2)
    (h : GreenTrace (greenGenerator d hd b c) w 0) : ∀ t,w t=0 := by
  obtain ⟨k,_,hK⟩ := green_generator_dissipation d hd b c
  exact green_zero_trace_of_dissipation d hd b c w k hK h

theorem green_unique_trace (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) {w u : TimeInterval T → CellL2} {f : CellL2}
    (h : GreenTrace (greenGenerator d hd b c) w f)
    (j : GreenTrace (greenGenerator d hd b c) u f) : w=u := by
  have hh := h.sub j
  rw [sub_self] at hh
  funext t
  exact sub_eq_zero.mp (green_zero_trace d hd b c _ hh t)
end KS.Stability