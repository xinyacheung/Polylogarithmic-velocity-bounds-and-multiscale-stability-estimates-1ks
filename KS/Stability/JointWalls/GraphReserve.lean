import KS.Stability.JointWalls.LeafShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
namespace JointWallLeaf
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (P : JointWallLeaf φ hφ Mc Mm)
theorem child_with_endpoint (u k : ℝ) (hs : 0<P.start) (hk : 1≤k)
    (hd : ∀ t,0<affineWall P.duration P.dc P.ec t)
    (hU : ∀ t : TimeInterval P.duration,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (P.start+t.val)
      (affineWall P.duration P.lc P.vc t+affineWall P.duration P.dc P.ec t*y.val)-u|≤k^3) :
    ‖P.W.path (terminalTime P.duration)‖^2+P.child/39 ≤ ‖P.f‖^2*Real.exp (129*k^4*P.duration.val) := by
  let T := P.duration
  let θ := projIcc 0 T.val T.property
  have zero (r : ℝ) : affineTiltState P.W 0 0 0 0 r=P.W.path (θ r) ∧
      affineTiltCurvature P.W 0 0 0 0 r=P.W.curvature r := by
    have H := affine_tilt_factor P.W 0 0 0 0 r
    simpa only [zero_mul,mul_zero,zero_add,add_zero,Real.exp_zero,one_smul,cell_exp_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_smul,add_zero] using H
  have E := actual_physical_tilt_reserved P.W hs hd 0 u 0 k hk (by simpa using zero_le_one.trans hk)
    hU T.val ⟨T.property,le_rfl⟩
  have hj := (moving_child_jet_dissipation P.W hd k hk).2
  have terminal : θ T.val=terminalTime T := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  simp only [zero_mul,zero,terminal,Real.exp_zero,one_smul,cell_exp_zero,
    intervalIntegral.integral_of_le T.property] at E
  change P.child≤39*_ at hj
  linarith only [E,hj]
end JointWallLeaf
end KS.Stability