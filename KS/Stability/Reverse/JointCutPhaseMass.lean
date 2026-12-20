import KS.Stability.Reverse.JointActualPhaseValue
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- Only the signed total mass of the true wave derivative is used. Even
with an oscillatory tail the fixed plateau cutoff leaves a nonzero mass. -/
theorem reverse_joint_cut_phase_mass (Φ χ : ℝ → ℝ)
    (df : Differentiable ℝ Φ) (dI : Integrable (deriv Φ))
    (left : Tendsto Φ atBot (𝓝 1)) (right : Tendsto Φ atTop (𝓝 (-1)))
    (cw : Measurable χ) (range : ∀ x,χ x∈Icc (0:ℝ) 1) {H : ℝ}
    (flat : ∀ x,|x|≤H → χ x=1) (tail : (∫ x in {x : ℝ | H < |x|}, |deriv Φ x|)≤1) :
    let w := fun x => χ x*deriv Φ x
    Integrable w ∧ 1≤|∫ x,w x| := by
  intro w
  have total := integral_of_hasDerivAt_of_tendsto (fun x => (df x).hasDerivAt) dI left right
  norm_num at total
  let T := {x : ℝ | H < |x|}
  have mt : MeasurableSet T := measurableSet_lt measurable_const (continuous_abs : Continuous (fun x : ℝ => |x|)).measurable
  have iw : Integrable w := dI.abs.mono (cw.aestronglyMeasurable.mul dI.aestronglyMeasurable)
    (Eventually.of_forall (fun x => by
      change ‖χ x*deriv Φ x‖≤‖|deriv Φ x|‖
      simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (range x).1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (range x).2 (abs_nonneg (deriv Φ x))))
  have bound : ∀ x,|w x-deriv Φ x|≤T.indicator (fun z => |deriv Φ z|) x := by
    intro x
    dsimp only [w]
    by_cases h : x∈T
    · rw [indicator_of_mem h,show χ x*deriv Φ x-deriv Φ x=(χ x-1)*deriv Φ x by ring,abs_mul,
        abs_of_nonpos (sub_nonpos.mpr (range x).2)]
      nlinarith only [mul_nonneg (range x).1 (abs_nonneg (deriv Φ x))]
    · simp [indicator_of_notMem h,flat x (le_of_not_gt h)]
  have A := (abs_integral_le_integral_abs (f:=fun x => w x-deriv Φ x)).trans
    (integral_mono (iw.sub dI).abs (dI.abs.indicator mt) bound)
  rw [integral_sub iw dI,total,integral_indicator mt] at A
  have A' := (abs_le.mp (A.trans tail)).2
  refine ⟨iw,?_⟩
  have neg : (∫ x,w x)≤-1 := by linarith
  rw [abs_of_nonpos (by linarith : (∫ x,w x)≤0)]
  linarith
end KS.Stability
