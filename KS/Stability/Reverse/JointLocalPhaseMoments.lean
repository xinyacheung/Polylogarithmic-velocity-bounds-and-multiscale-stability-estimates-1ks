import KS.Stability.Reverse.JointCutPhaseMass
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- Uniform first moment and exterior mass of the original wave dominate
the corresponding quantities for every actual cutoff, with sign retained
in the denominator. -/
theorem reverse_joint_local_phase_moments (Φ χ : ℝ → ℝ)
    (df : Differentiable ℝ Φ) (dI : Integrable (deriv Φ))
    (mI : Integrable (fun x => |x| *|deriv Φ x|))
    (left : Tendsto Φ atBot (𝓝 1)) (right : Tendsto Φ atTop (𝓝 (-1)))
    (cw : Measurable χ) (range : ∀ x,χ x∈Icc (0:ℝ) 1) {H T : ℝ}
    (flat : ∀ x,|x|≤H → χ x=1)
    (tail : (∫ x in {x : ℝ | H < |x|}, |deriv Φ x|)≤min 1 T) :
    let w := fun x => χ x*deriv Φ x
    Integrable w ∧ 1≤|∫ x,w x| ∧ Integrable (fun x => |x| *|w x|) ∧
      (∫ x, |x| *|w x|)≤(∫ x, |x| *|deriv Φ x|) ∧
      (∫ x in {x : ℝ | H < |x|}, |w x|)≤T := by
  intro w
  obtain ⟨iw,den⟩ := reverse_joint_cut_phase_mass Φ χ df dI left right cw range flat (tail.trans (min_le_left _ _))
  have bw (x : ℝ) : |w x|≤|deriv Φ x| := by
    change |χ x*deriv Φ x|≤_
    rw [abs_mul,abs_of_nonneg (range x).1]
    simpa using mul_le_mul_of_nonneg_right (range x).2 (abs_nonneg (deriv Φ x))
  have b (x : ℝ) := mul_le_mul_of_nonneg_left (bw x) (abs_nonneg x)
  have im : Integrable (fun x => |x| *|w x|) :=
    mI.mono (continuous_abs.aestronglyMeasurable.mul iw.abs.aestronglyMeasurable)
      (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs,abs_mul,abs_abs] using b x))
  refine ⟨iw,den,im,integral_mono im mI b,?_⟩
  exact (integral_mono iw.abs.integrableOn dI.abs.integrableOn bw).trans (tail.trans (min_le_right _ _))
end KS.Stability
