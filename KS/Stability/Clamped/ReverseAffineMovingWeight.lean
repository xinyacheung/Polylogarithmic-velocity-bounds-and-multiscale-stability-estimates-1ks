import KS.Stability.Clamped.ReverseMovingSpatialTest
import KS.Stability.Estimates.AffineTimeTestJet
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
private theorem restrict_slots_of_inclusion (j : Fin 3 → C(ℝ,ℝ)) :
    restrictTriple j=spatialTestRestrict (j 0) (j 1) (j 2) := by
  funext i
  fin_cases i <;> rfl
/-- The time-dependent physical exponential, including the spatial jet of
its time derivative, is an admissible test of the actual weak evolution. -/
theorem reverse_affine_moving_weight {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,b t y= (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val) (A B C D : ℝ) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let q := fun t => restrictTriple (affineTimeTest A B C D t)
    let w := fun t => restrictTriple (affineTimeTestD A B C D t)
    reverseTestEnergy W h (q h)-reverseTestEnergy W a (q a)=
      ∫ r in a..h,reverseTestRate W F r (q r)+reverseTestEnergy W r (w r) := by
  intro F q w
  have H := affine_time_test_compact_jet A B C D
  apply reverse_moving_spatial_test W hs hd b c hc a h ha hah ht q w H.2 H.1
  intro r _ j hj
  have Hj := affine_time_test_qualified A B C D r
  rcases hj with heq | heq
  · subst j
    exact ⟨_,_,_,restrict_slots_of_inclusion _,Hj.1,Hj.2.1⟩
  · have hh : j=w r := heq
    subst j
    exact ⟨_,_,_,restrict_slots_of_inclusion _,Hj.2.2.1,Hj.2.2.2⟩
end KS.Stability