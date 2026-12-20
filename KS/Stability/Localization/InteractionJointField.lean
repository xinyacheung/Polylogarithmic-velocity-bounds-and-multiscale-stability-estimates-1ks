import KS.Stability.FiniteIntervals.HLJointHeight
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- The actual potential is continuous on every positive finite box. The
auxiliary compact-rectangle extrema are used only to justify continuity. -/
theorem local_slow_height_cont (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h : ℝ} (lp : 0<L) (htime : ∀ t∈Icc a b,0<epoch+r^4*(L*t)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc l h) := by
  intro F
  let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
  let box := Icc a b ×ˢ Icc l h
  have H (i : ℕ) (hi : i≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=l) (h:=h) htime i hi
  have c0 : ContinuousOn (fun z : ℝ×ℝ => U z.1 z.2) box := by simpa only [U,iteratedDeriv_zero] using H 0 (by decide)
  have c1 : ContinuousOn (fun z : ℝ×ℝ => deriv (U z.1) z.2) box := by simpa only [U,iteratedDeriv_one] using H 1 (by decide)
  have c3 : ContinuousOn (fun z : ℝ×ℝ => iteratedDeriv 3 (U z.1) z.2) box := H 3 (by decide)
  let e := fun z : ℝ×ℝ => -(L^3)⁻¹*iteratedDeriv 3 (U z.1) z.2-(r^2/L)*deriv (U z.1) z.2
  have ce : ContinuousOn e box := ((continuousOn_const (c:= -(L^3)⁻¹)).mul c3).sub ((continuousOn_const (c:=r^2/L)).mul c1)
  have cmp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hm⟩ := (cmp.image_of_continuousOn c0.abs).bddAbove
  obtain ⟨E,he⟩ := (cmp.image_of_continuousOn ce.abs).bddAbove
  apply finite_HL_joint_height φ hφ (M:=max 0 M) (E:=max 0 E) lp (le_max_left ..) (le_max_left ..) htime
  intro t ht x hx
  exact ⟨(hm ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right ..),(he ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right ..)⟩
end KS.Stability