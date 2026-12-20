import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem plane_measure_preserving_reflection (x : ℝ × ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => x-z) volume volume :=
  ((volume : Measure ℝ).measurePreserving_sub_left x.1).prod ((volume : Measure ℝ).measurePreserving_sub_left x.2)
/-- For an axis-Lipschitz test, its mollified derivative is the same
kernel applied to the measurable derivative, at every observation point. -/
theorem mollified_axis_derivative (k h g : ℝ × ℝ → ℝ)
    (hk : Integrable k volume) (hh : Measurable h) (hg : Measurable g)
    (M : ℝ) (hm : ∀ z,|h z|≤M) (v : ℝ × ℝ) (K : ℝ≥0)
    (hLip : ∀ z,LipschitzWith K (fun t : ℝ => h (z+t • v)))
    (hD : ∀ᵐ z ∂volume,HasDerivAt (fun t : ℝ => h (z+t • v)) (g z) 0)
    (x : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => ∫ z,k z*h ((x-z)+t • v) ∂volume)
      (∫ z,k z*g (x-z) ∂volume) 0 := by
  let bd := fun z => ‖k z‖*(K:ℝ)
  let F := fun (t : ℝ) (z : ℝ × ℝ) => k z*h ((x-z)+t • v)
  have hme (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    hk.aestronglyMeasurable.mul (hh.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => (x-z)+t • v))).aestronglyMeasurable
  have hi : Integrable (F 0) volume := by
    apply (hk.norm.mul_const M).mono' (hme 0)
    exact Eventually.of_forall (fun z => by
      change ‖k z*h _‖≤_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _))
  apply (hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (bound := bd) (s := (univ : Set ℝ))
    univ_mem (Eventually.of_forall hme) hi
    (hk.aestronglyMeasurable.mul (hg.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => x-z))).aestronglyMeasurable) ?_ (hk.norm.mul_const K) ?_).2
  · apply Eventually.of_forall
    intro z
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a _ b _
    change dist (k z*h ((x-z)+a • v)) (k z*h ((x-z)+b • v))≤_
    rw [Real.dist_eq,←mul_sub,abs_mul]
    have L := (hLip (x-z)).dist_le_mul a b
    change |h ((x-z)+a • v)-h ((x-z)+b • v)|≤_ at L
    have H := mul_le_mul_of_nonneg_left L (abs_nonneg (k z))
    simpa [bd,Real.norm_eq_abs,abs_mul,abs_of_nonneg K.property,mul_assoc] using H
  · have D := (plane_measure_preserving_reflection x).quasiMeasurePreserving.ae hD
    filter_upwards [D] with z hz
    exact hz.const_mul (k z)
end KS.Stability