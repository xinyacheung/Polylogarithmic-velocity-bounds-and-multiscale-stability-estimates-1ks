import KS.Stability.PhysicalSpace.ActualMovingSpatialTest
import KS.Stability.Estimates.AffineTimeTestJet
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Pointwise classical jets on a smooth approximation suffice. The
identity only integrates the zeroth spatial component of its time derivative. -/
theorem smooth_spacetime_test_compact (j w : ℝ → Fin 3 → C(ℝ,ℝ))
    (hw : ∀ i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => w z.1 i z.2.val))
    (hder : ∀ t y i,HasDerivAt (fun r => j r i y) (w t i y) t) :
    let q := fun t => restrictTriple (j t)
    let h := fun t => restrictTriple (w t)
    Continuous h ∧ ∀ t,HasDerivAt q (h t) t := by
  intro q h
  have hc (i : Fin 3) : Continuous (fun t => h t i) :=
    by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact hw i
  refine ⟨continuous_pi hc,?_⟩
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  exact wall_profile_time_derivative (fun t => q t i) (fun t => h t i)
    (t-1) (t+1) t ⟨by linarith,by linarith⟩ (hc i) (fun r _ y => hder r y.val i)
private theorem restrict_slots (j : Fin 3 → C(ℝ,ℝ)) :
    restrictTriple j=spatialTestRestrict (j 0) (j 1) (j 2) := by
  funext i; fin_cases i <;> rfl
theorem actual_smooth_spacetime_test {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val) (j w : ℝ → Fin 3 → C(ℝ,ℝ))
    (hw : ∀ i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => w z.1 i z.2.val))
    (hder : ∀ t y i,HasDerivAt (fun r => j r i y) (w t i y) t)
    (hspace : ∀ t ∈ Icc a h,∀ g ∈ ({j t,w t} : Set (Fin 3 → C(ℝ,ℝ))),
      (∀ y,HasDerivAt (g 0) (g 1 y) y) ∧ (∀ y,HasDerivAt (g 1) (g 2 y) y)) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    let q := fun t => restrictTriple (j t)
    actualTestEnergy W h (q h)-actualTestEnergy W a (q a)=
      ∫ r in a..h,actualTestRate W F r (q r)+actualTestEnergy W r (restrictTriple (w r)) := by
  intro F q
  obtain ⟨cw,cq⟩ := smooth_spacetime_test_compact j w hw hder
  apply actual_moving_spatial_test W hs hd b c hc a h ha hah ht q _ cq cw
  intro r hr k hk
  rcases hk with heq | heq
  · subst k
    have H := hspace r hr (j r) (by simp)
    exact ⟨_,_,_,restrict_slots _,H.1,H.2⟩
  · have hh : k=restrictTriple (w r) := heq
    subst k
    have H := hspace r hr (w r) (by simp)
    exact ⟨_,_,_,restrict_slots _,H.1,H.2⟩
end KS.Stability