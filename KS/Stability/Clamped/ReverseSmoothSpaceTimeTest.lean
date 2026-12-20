import KS.Stability.Estimates.SmoothSpaceTimeTest
import KS.Stability.Clamped.ReverseMovingSpatialTest
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
private theorem reverse_restrict_slots (j : Fin 3 → C(ℝ,ℝ)) :
    restrictTriple j=spatialTestRestrict (j 0) (j 1) (j 2) := by
  funext i; fin_cases i <;> rfl
theorem reverse_smooth_spacetime_test {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val) (j w : ℝ → Fin 3 → C(ℝ,ℝ))
    (hw : ∀ i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => w z.1 i z.2.val))
    (hder : ∀ t y i,HasDerivAt (fun r => j r i y) (w t i y) t)
    (hspace : ∀ t ∈ Icc a h,∀ g ∈ ({j t,w t} : Set (Fin 3 → C(ℝ,ℝ))),
      (∀ y,HasDerivAt (g 0) (g 1 y) y) ∧ (∀ y,HasDerivAt (g 1) (g 2 y) y)) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let q := fun t => restrictTriple (j t)
    reverseTestEnergy W h (q h)-reverseTestEnergy W a (q a)=
      ∫ r in a..h,reverseTestRate W F r (q r)+reverseTestEnergy W r (restrictTriple (w r)) := by
  intro F q
  obtain ⟨cw,cq⟩ := smooth_spacetime_test_compact j w hw hder
  apply reverse_moving_spatial_test W hs hd b c hc a h ha hah ht q _ cq cw
  intro r hr k hk
  rcases hk with heq | heq
  · subst k
    have H := hspace r hr (j r) (by simp)
    exact ⟨_,_,_,reverse_restrict_slots _,H.1,H.2⟩
  · have hh : k=restrictTriple (w r) := heq
    subst k
    have H := hspace r hr (w r) (by simp)
    exact ⟨_,_,_,reverse_restrict_slots _,H.1,H.2⟩
end KS.Stability