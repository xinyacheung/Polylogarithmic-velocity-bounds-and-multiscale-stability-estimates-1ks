import KS.Stability.Estimates.SpatialTestPair
import KS.Stability.Estimates.MovingDualTest
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f)
noncomputable def actualTestEnergy (r : ℝ) : SpatialTestCoefficients →L[ℝ] ℝ :=
  let p := W.path (projIcc 0 T.val T.property r)
  spatialTestPair 0 p p
noncomputable def actualTestRate (F : ℝ → CellL2) (r : ℝ) : SpatialTestCoefficients →L[ℝ] ℝ :=
  let z := W.curvature r
  let p := W.path (projIcc 0 T.val T.property r)
  (2:ℝ) • spatialTestPair 0 (F r) z+(4:ℝ) • spatialTestPair 1 (F r) (cellVolterra z)+
    (2:ℝ) • spatialTestPair 2 (F r) p
theorem actual_test_rows_integrable (F : ℝ → CellL2) (hF : MemLp F 2 (timeMeasure T)) :
    DualIntegrable (actualTestEnergy W) (timeMeasure T) ∧ DualIntegrable (actualTestRate W F) (timeMeasure T) := by
  let p := fun r => W.path (projIcc 0 T.val T.property r)
  have hp := actual_clamped_path_memLp W
  have hz := Lp.memLp W.curvature
  have hy := time_volterra_memLp _ hz
  exact ⟨spatial_test_pair_integrable 0 p p hp hp,
    (((spatial_test_pair_integrable 0 F _ hF hz).smul (2:ℝ)).add
      ((spatial_test_pair_integrable 1 F _ hF hy).smul (4:ℝ))).add
      ((spatial_test_pair_integrable 2 F _ hF hp).smul (2:ℝ))⟩
theorem actual_test_fixed_row (hs : 0<s) (hd : ∀ t,0<d t) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (q x y : C(ℝ,ℝ)) (hq : ∀ z,HasDerivAt q (x z) z) (hx : ∀ z,HasDerivAt x (y z) z)
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    let j := spatialTestRestrict q x y
    actualTestEnergy W h j-actualTestEnergy W a j = ∫ r in a..h,actualTestRate W F r j := by
  intro F j
  let R := fixedWeightCurvature W q x y
  have H := actual_fixed_weight_energy W q x y hs hd b c hc hq hx a h ha hah ht
  change _=∫ r in a..h,inner ℝ (F r) ((R+R) r) at H
  apply H.trans
  rw [intervalIntegral.integral_of_le hah,intervalIntegral.integral_of_le hah]
  apply integral_congr_ae
  have sub : Ioc a h ⊆ Ioc (0:ℝ) T.val := fun _ h => ⟨ha.trans_lt h.1,h.2.trans ht.le⟩
  have hz := ae_mono (Measure.restrict_mono_set (μ := volume) sub) (fixed_weight_curvature_ae W q x y)
  filter_upwards [hz,ae_restrict_of_ae (μ := volume) (s := Ioc a h) (Lp.coeFn_add R R)] with r hr hadd
  rw [hadd,Pi.add_apply,inner_add_right]
  change R r=_ at hr
  rw [hr]
  dsimp only [fixedWeightCurvatureProfile]
  simp only [inner_add_right,inner_smul_right]
  change _=2*inner ℝ (F r) (cellMulC q (W.curvature r))+4*inner ℝ (F r) (cellMulC x (cellVolterra (W.curvature r)))+
    2*inner ℝ (F r) (cellMulC y (W.path (projIcc 0 T.val T.property r)))
  ring
end KS.Stability