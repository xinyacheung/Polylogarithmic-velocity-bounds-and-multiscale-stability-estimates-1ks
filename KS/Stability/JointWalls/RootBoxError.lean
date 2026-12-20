import KS.Stability.JointWalls.RootBoxSquare
import KS.Stability.JointWalls.RootAdjointReceiver
import KS.Stability.Estimates.ShellTimeCauchy
import KS.Stability.Clamped.ReverseFixedWeightEnergy
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform dual error in the original line norm. The spatial Jacobian in
the pulled energy cancels the physical normalization of the endpoint. -/
theorem joint_wall_root_box_error {H : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a l d M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ a (affineWall H l 0) (affineWall H d 0) 0 0 M g)
    (ha : 0<a) (hd : 0<d) (u k : ℝ) (hk : 1≤k)
    (slope : ∀ t : TimeInterval H,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (a+t.val) (l+d*y.val)-u|≤k^3)
    (E : ℝ × ℝ → ℝ) (Q : C(TimeInterval H,CellL2))
    (hE : Integrable (fun p=>(E p)^2) ((volume.restrict (Ioc a (a+H.val))).prod volume))
    (rep : ∀ r : TimeInterval H,(Q r : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>E (a+H.val-r.val,l+d*y)) :
    let θ := projIcc 0 H.val H.property
    Real.sqrt d*|∫ r in (0:ℝ)..H.val,inner ℝ (Q (θ r)) (W.agePath (θ r))|≤
      Real.sqrt (∫ p,(E p)^2 ∂((volume.restrict (Ioc a (a+H.val))).prod volume))*
        Real.sqrt (H.val*(‖g‖^2*Real.exp (129*k^4*H.val))) := by
  intro θ
  let μ := timeMeasure H
  let : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure]⟩
  let w := fun r => W.agePath (θ r)
  let q := fun r => Q (θ r)
  have wp : MemLp w 2 μ := reverse_age_path_memLp W
  have cq : Continuous q := Q.continuous.comp continuous_projIcc
  have qp : MemLp q 2 μ := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) H.val) cq.continuousOn
    apply MemLp.of_bound cq.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=H.val))] with r hr
    exact hB r (mem_Icc_of_Ioc hr)
  have ii : Integrable (fun r => inner ℝ (q r) (w r)) μ :=
    (memLp_one_iff_integrable.mp (qp.norm.fun_mul (r:=1) wp.norm)).mono'
      (qp.aestronglyMeasurable.inner wp.aestronglyMeasurable)
      (Eventually.of_forall (fun r=>norm_inner_le_norm _ _))
  have C := shell_time_cauchy μ _ (fun r=>‖q r‖) (fun r=>‖w r‖) 1 zero_le_one ii qp.norm wp.norm
    (Eventually.of_forall (fun _=>norm_nonneg _)) (Eventually.of_forall (fun _=>norm_nonneg _))
    (Eventually.of_forall (fun r=>by simpa only [one_mul,←Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (q r) (w r)))
  simp only [one_mul] at C
  have width (z : TimeInterval H) : 0<affineWall H d 0 z := by simpa [affineWall] using hd
  have WB (z : TimeInterval H) : ‖W.agePath z‖^2≤‖g‖^2*Real.exp (129*k^4*H.val) := by
    have Hc := joint_wall_root_adjoint_cell W ha width u k hk
      (fun t y=>by simpa [affineWall] using slope t y) (timeReverse H z)
    change ‖W.agePath (timeReverse H (timeReverse H z))‖^2≤_ at Hc
    rw [reverse_time_twice] at Hc
    apply Hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (sq_nonneg _))
    apply mul_le_mul_of_nonneg_left (sub_le_self _ (timeReverse H z).property.1)
    positivity
  have intW : (∫ r,(‖w r‖)^2 ∂μ)≤H.val*(‖g‖^2*Real.exp (129*k^4*H.val)) := by
    have bound := integral_mono ((memLp_two_iff_integrable_sq wp.norm.aestronglyMeasurable).mp wp.norm)
      (integrable_const (μ:=μ) (‖g‖^2*Real.exp (129*k^4*H.val))) (fun r=>WB (θ r))
    simpa [μ,timeMeasure,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal H.property,smul_eq_mul] using bound
  have intQ := joint_wall_root_box_square H a l d hd E Q hE rep
  rw [intervalIntegral.integral_of_le H.property] at intQ ⊢
  have cQ := Real.sqrt_le_sqrt intQ
  rw [Real.sqrt_mul hd.le] at cQ
  calc _ ≤ Real.sqrt d*(Real.sqrt (∫ r,(‖q r‖)^2 ∂μ)*Real.sqrt (∫ r,(‖w r‖)^2 ∂μ)) :=
             mul_le_mul_of_nonneg_left C (Real.sqrt_nonneg _)
       _ = (Real.sqrt d*Real.sqrt (∫ r,(‖q r‖)^2 ∂μ))*Real.sqrt (∫ r,(‖w r‖)^2 ∂μ) := (mul_assoc ..).symm
       _ ≤ _ := mul_le_mul cQ (Real.sqrt_le_sqrt intW) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
end KS.Stability
