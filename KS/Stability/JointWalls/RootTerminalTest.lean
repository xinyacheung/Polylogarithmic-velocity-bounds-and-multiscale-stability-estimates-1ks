import KS.Stability.JointWalls.RootBoxError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Test the finite root against the terminal cutoff itself. The right
side multiplies the initial datum by the actual finite-root norm bound;
all finite-window growth enters only the vanishing residual term. -/
theorem joint_wall_root_terminal_test {H : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a l d M : ℝ} (g p : CellL2)
    (W : ReverseClampedEvolution φ hφ a (affineWall H l 0) (affineWall H d 0) 0 0 M g)
    (ha : 0<a) (hd : 0<d) (u k K : ℝ) (hk : 1≤k) (hK : 0≤K)
    (slope : ∀ t : TimeInterval H,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (a+t.val) (l+d*y.val)-u|≤k^3)
    (endpoint : ‖W.agePath (terminalTime H)‖≤K*‖g‖)
    (E : ℝ × ℝ → ℝ) (Z : C(TimeInterval H,CellL2))
    (hE : Integrable (fun p=>(E p)^2) ((volume.restrict (Ioc a (a+H.val))).prod volume))
    (rep : ∀ r : TimeInterval H,(Z r : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>E (a+H.val-r.val,l+d*y))
    (balance : inner ℝ g g-inner ℝ p (W.agePath (terminalTime H))=
      ∫ r in (0:ℝ)..H.val,inner ℝ (Z (projIcc 0 H.val H.property r)) (W.agePath (projIcc 0 H.val H.property r))) :
    Real.sqrt d*‖g‖≤K*(Real.sqrt d*‖p‖)+Real.sqrt (∫ p,(E p)^2 ∂((volume.restrict (Ioc a (a+H.val))).prod volume))*
      Real.sqrt (H.val*Real.exp (129*k^4*H.val)) := by
  let e := Real.sqrt (∫ p,(E p)^2 ∂((volume.restrict (Ioc a (a+H.val))).prod volume))
  let C := Real.sqrt (H.val*Real.exp (129*k^4*H.val))
  have gnon := norm_nonneg g
  by_cases hg : ‖g‖=0
  · rw [hg,mul_zero]
    positivity
  have gp : 0<‖g‖ := lt_of_le_of_ne gnon (Ne.symm hg)
  have EB := joint_wall_root_box_error W ha hd u k hk slope E Z hE rep
  dsimp only at EB
  rw [←balance,real_inner_self_eq_norm_sq] at EB
  have sc : Real.sqrt (H.val*(‖g‖^2*Real.exp (129*k^4*H.val)))=C*‖g‖ := by
    rw [show H.val*(‖g‖^2*Real.exp (129*k^4*H.val))=(H.val*Real.exp (129*k^4*H.val))*‖g‖^2 by ring,
      Real.sqrt_mul (mul_nonneg H.property (Real.exp_pos _).le),Real.sqrt_sq gnon]
  rw [sc] at EB
  change Real.sqrt d*|‖g‖^2-inner ℝ p (W.agePath (terminalTime H))|≤e*(C*‖g‖) at EB
  have one := (mul_le_mul_of_nonneg_left (le_abs_self (‖g‖^2-inner ℝ p (W.agePath (terminalTime H)))) (Real.sqrt_nonneg d)).trans EB
  have prod := (real_inner_le_norm p _).trans (mul_le_mul_of_nonneg_left endpoint (norm_nonneg p))
  have two := mul_le_mul_of_nonneg_left prod (Real.sqrt_nonneg d)
  apply (le_of_mul_le_mul_right (b:=Real.sqrt d*‖g‖) (c:=K*(Real.sqrt d*‖p‖)+e*C) (a:=‖g‖) _ gp)
  nlinarith only [one,two]
end KS.Stability