import KS.Stability.Clamped.ReversePhysicalTiltReserved
import KS.Stability.PhysicalSpace.ActualChildGraphRate
import KS.Stability.JointWalls.WallSpatialEmbedding
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform in the finite cutoff box and in both wall speeds, even
for an observation taken in the interior of a chronological time cell. -/
theorem joint_wall_root_adjoint_cell {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s l d v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s (affineWall T l v) (affineWall T d e) v e M f)
    (hs : 0<s) (width : ∀ t,0<affineWall T d e t) (u k : ℝ) (hk : 1≤k)
    (slope : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val)
      (affineWall T l v t+affineWall T d e t*y.val)-u|≤k^3)
    (t : TimeInterval T) :
    ‖W.physicalPath t‖^2≤‖f‖^2*Real.exp (129*k^4*(T.val-t.val)) := by
  let r := timeReverse T t
  have H := reverse_physical_tilt_reserved W hs width 0 u 0 k hk
    (by simpa only [abs_zero] using zero_le_one.trans hk) slope r.val r.property
  simp only [zero_mul,neg_zero,Real.exp_zero,one_smul,cell_exp_zero] at H
  have nonneg : 0≤(∫ a in 0..r.val,
    (affineWall T d e (timeReverse T (projIcc 0 T.val T.property a)))⁻¹^4*
      ‖reverseAffineTiltCurvature W 0 0 0 0 a‖^2+
      k^4*‖reverseAffineTiltState W 0 0 0 0 a‖^2) :=
    intervalIntegral.integral_nonneg r.property.1 (fun _ _ => by positivity)
  have F := (reverse_affine_tilt_factor W 0 0 0 0 r.val).1
  simp only [zero_mul,add_zero,Real.exp_zero,one_smul,cell_exp_zero,show projIcc 0 T.val T.property r.val=r from Subtype.ext (congrArg Subtype.val (projIcc_of_mem T.property r.property))] at F
  have bound := (le_add_of_nonneg_right nonneg).trans H
  rw [F] at bound
  exact bound

end KS.Stability
