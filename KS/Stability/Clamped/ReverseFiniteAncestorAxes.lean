import KS.Stability.PhysicalSpace.ActualFiniteObservedMaterial
import KS.Stability.PhysicalSpace.ActualObservedLayerBoundedFields
import KS.Stability.FiniteIntervals.AncestorUniformTimeModulus

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability

/-- The spatial modulus is for the SAME clipped physical observation,
uniform in time, not an extension chosen separately at each time. -/
theorem observed_layer_space_lipschitz {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    ∃ C : NNReal, ∀ t, LipschitzWith C (fun x => j.observe p s₀ x t) := by
  let C : NNReal := ⟨|j.θ/2| *(2*(j.L:ℝ)),by positivity⟩
  refine ⟨C,fun t => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h := finiteClippedEnvelopeGap_space_lipschitz
    (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.hAge
    j.L.coe_nonneg j.spaceLip t
    (x+p*(t-s₀)-j.speed*(t-j.epoch)) (y+p*(t-s₀)-j.speed*(t-j.epoch))
  rw [show (x+p*(t-s₀)-j.speed*(t-j.epoch))-
    (y+p*(t-s₀)-j.speed*(t-j.epoch))=x-y by ring] at h
  rw [Real.dist_eq,Real.dist_eq]
  change |j.θ/2*_ - j.θ/2*_| ≤ (C:ℝ)*|x-y|
  rw [←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by change |j.θ/2| * (2*(j.L:ℝ)*|x-y|) = (|j.θ/2| * (2*(j.L:ℝ)))*|x-y|; ring)

/-- Product-full differentiability in BOTH axes. This also supplies
the common set on which finite sums have their actual derivatives. -/
theorem observed_layer_axes_ae {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    ∀ᵐ z ∂((volume:Measure ℝ).prod volume),
      DifferentiableAt ℝ (j.observe p s₀ z.2) z.1 ∧
      DifferentiableAt ℝ (fun x => j.observe p s₀ x z.1) z.2 := by
  obtain ⟨Ct,ht⟩ := j.observe_uniform_time_lipschitz p s₀
  obtain ⟨Cx,hx⟩ := observed_layer_space_lipschitz j p s₀
  have hc := j.observe_joint_continuous p s₀
  have hcs : Continuous (Function.uncurry (j.observe p s₀)) :=
    (hc.comp continuous_swap).congr (by rintro ⟨x,t⟩; rfl)
  have htm : ∀ᵐ z ∂((volume:Measure ℝ).prod volume),
      DifferentiableAt ℝ (j.observe p s₀ z.1) z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_of_differentiableAt_with_param ℝ hcs)).2
    exact Eventually.of_forall fun x => (ht x).ae_differentiableAt_real
  have htime := (Measure.measurePreserving_swap (μ := (volume:Measure ℝ))
    (ν := (volume:Measure ℝ))).quasiMeasurePreserving.ae htm
  have hspace : ∀ᵐ z ∂((volume:Measure ℝ).prod volume),
      DifferentiableAt ℝ (fun x => j.observe p s₀ x z.1) z.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_of_differentiableAt_with_param ℝ (f := fun t x => j.observe p s₀ x t) hc)).2
    exact Eventually.of_forall fun t => (hx t).ae_differentiableAt_real
  filter_upwards [htime,hspace] with z ht hx
  exact ⟨ht,hx⟩

/-- Actual derivatives of a finite family, with a single product-full set. -/
theorem finite_observed_axes_ae {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    ∀ᵐ z ∂((volume:Measure ℝ).prod volume),
      HasDerivAt (fun t => ∑ i,(j i).observe p s₀ z.2 t)
        (∑ i,deriv ((j i).observe p s₀ z.2) z.1) z.1 ∧
      HasDerivAt (fun x => ∑ i,(j i).observe p s₀ x z.1)
        (∑ i,deriv (fun x => (j i).observe p s₀ x z.1) z.2) z.2 := by
  have H := ae_all_iff.2 (fun i => observed_layer_axes_ae (j i) p s₀)
  filter_upwards [H] with z hz
  exact ⟨HasDerivAt.fun_sum fun i _ => (hz i).1.hasDerivAt,
    HasDerivAt.fun_sum fun i _ => (hz i).2.hasDerivAt⟩

/-- These two genuine derivatives have measurable representatives and
uniform finite-window bounds; none of these bounds is a new growth rate. -/
theorem finite_observed_derivative_fields {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    Measurable (fun z : ℝ × ℝ => ∑ i,deriv ((j i).observe p s₀ z.2) z.1) ∧
    Measurable (fun z : ℝ × ℝ => ∑ i,deriv (fun x => (j i).observe p s₀ x z.1) z.2) ∧
    ∃ Ct Cx : ℝ, 0 ≤ Ct ∧ 0 ≤ Cx ∧ ∀ z : ℝ × ℝ,
      |∑ i,deriv ((j i).observe p s₀ z.2) z.1| ≤ Ct ∧
      |∑ i,deriv (fun x => (j i).observe p s₀ x z.1) z.2| ≤ Cx := by
  have ht (i : Fin n) := (j i).observe_time_deriv_info p s₀
  choose Cx hx using fun i => observed_layer_space_lipschitz (j i) p s₀
  refine ⟨Finset.measurable_sum _ (fun i _ => (ht i).1),
    Finset.measurable_sum _ (fun i _ => measurable_deriv_with_param (f := fun t x => (j i).observe p s₀ x t) ((j i).observe_joint_continuous p s₀)),
    ∑ i,|(j i).θ/2| *(2*((j i).K:ℝ)+2*((j i).L:ℝ)*|p-(j i).speed|),
    ∑ i,(Cx i:ℝ),by positivity,by positivity,?_⟩
  intro z
  constructor
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (ht i).2 z)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀:=z.2) (hx i z.1)

end KS.Stability
