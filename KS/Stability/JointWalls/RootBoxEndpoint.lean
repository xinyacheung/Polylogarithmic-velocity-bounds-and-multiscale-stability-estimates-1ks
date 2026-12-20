import KS.Stability.JointWalls.WallSpatialEmbedding
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffTraces
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The factor d is the Jacobian of the root pullback. This identity
applies to any a.e. representative and uses no boundary regularity. -/
theorem joint_wall_root_box_norm (l d : ℝ) (hd : 0<d) (V : ℝ → ℝ) (q : CellL2)
    (rep : (q : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>V (l+d*y)) :
    d*‖q‖^2=∫ b in l..(l+d),(V b)^2 := by
  have Hn : ‖q‖^2=∫ y in (0:ℝ)..1,(V (l+d*y))^2 := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [rep] with y hy
    rw [Real.inner_apply,hy,sq]
  rw [Hn,←wall_integral_change l d hd]
  apply intervalIntegral.integral_congr
  intro b _
  have x : l+d*((b-l)/d)=b := by field_simp [hd.ne'];ring
  change V (l+d*((b-l)/d))^2=V b^2
  rw [x]

/-- At each endpoint the norm of the actual shrinking-coordinate cutoff
test converges to the physical whole-line norm with its exact Jacobian. -/
theorem joint_wall_root_box_endpoint (V : ℝ → ℝ) (hV : Integrable (fun x=>(V x)^2) volume)
    (q : ℕ → CellL2)
    (rep : ∀ n : ℕ, let R := (n:ℝ)+1
      (q n : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>physicalLinearizedHeightCutoff R (-3*R+6*R*y)*V (-3*R+6*R*y)) :
    Tendsto (fun n : ℕ=>Real.sqrt (6*((n:ℝ)+1))*‖q n‖) atTop (𝓝 (Real.sqrt (∫ x,(V x)^2))) := by
  have limit := physical_cutoff_rectangle_trace (fun x=>(V x)^2) hV
  apply (Real.continuous_sqrt.continuousAt.tendsto.comp limit).congr'
  apply Eventually.of_forall
  intro n
  let R := (n:ℝ)+1
  have Rpos : 0<R := by dsimp [R];positivity
  have H := joint_wall_root_box_norm (-3*R) (6*R) (by linarith) (fun x=>physicalLinearizedHeightCutoff R x*V x) (q n) (rep n)
  rw [show -3*R+6*R=3*R by ring] at H
  simp only [mul_pow] at H
  change Real.sqrt (∫ x in -(3*R)..3*R,physicalLinearizedHeightCutoff R x^2*V x^2)=_
  rw [show -(3*R)= -3*R by ring,←H,Real.sqrt_mul (by positivity : 0≤6*R),Real.sqrt_sq (norm_nonneg _)]
end KS.Stability