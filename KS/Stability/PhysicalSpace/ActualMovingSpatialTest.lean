import KS.Stability.PhysicalSpace.ActualSpatialTestRows
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f)
theorem actual_moving_spatial_test (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val)
    (q dq : ℝ → SpatialTestCoefficients) (hq : ∀ r,HasDerivAt q (dq r) r) (hdq : Continuous dq)
    (hjets : ∀ r ∈ Icc a h,∀ j ∈ ({q r,dq r} : Set SpatialTestCoefficients),
      ∃ u v w : C(ℝ,ℝ),j=spatialTestRestrict u v w ∧
        (∀ x,HasDerivAt u (v x) x) ∧ (∀ x,HasDerivAt v (w x) x)) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    actualTestEnergy W h (q h)-actualTestEnergy W a (q a)=
      ∫ r in a..h,actualTestRate W F r (q r)+actualTestEnergy W r (dq r) := by
  intro F
  have sub : Ioc a h ⊆ Ioc (0:ℝ) T.val := fun _ h => ⟨ha.trans_lt h.1,h.2.trans ht.le⟩
  have hF := (Lp.memLp F).mono_measure (Measure.restrict_le_self (s := Ioc (0:ℝ) T.val))
  obtain ⟨iE,iF⟩ := actual_test_rows_integrable W F hF
  apply moving_dual_test a h hah _ _ (iE.mono_measure (Measure.restrict_mono_set (μ := volume) sub))
    (iF.mono_measure (Measure.restrict_mono_set (μ := volume) sub)) q dq hq hdq
  intro t ht' r hr j hj
  obtain ⟨u,v,w,rfl,hu,hv⟩ := hjets t ht' j hj
  exact actual_test_fixed_row W hs hd b c hc u v w hu hv a r ha hr.1 (hr.2.trans_lt ht)
end KS.Stability