import KS.Stability.DeepWings.ActualShapeClockFromIntervals
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- A measurable selected phase does not have to be differentiated in
time. Compose the jointly measurable spatial second jet before
integrating its square over the actual physical interval. -/
theorem actual_deep_wing_selected_shape_integrable (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (ψ : ℝ → ℝ → ℝ) (S : ℝ → ℝ → ℝ → ℝ)
    (p : ℝ → ℝ) (hp : Measurable p) (J : (ℝ×ℝ)×ℝ → ℝ) (hJ : Measurable J)
    {a b c d B : ℝ} (ab : a≤b) (cd : c≤d) (_Bp : 0≤B)
    (jet : ∀ t q x,J ((t,q),x)=deriv (deriv (fun y =>
      ψ t y*(physicalKSHeightSlope φ hφ t y-S q t y))) x)
    (cap : ∀ t∈Icc a b,∀ x∈Icc c d,|J ((t,p t),x)|≤B) :
    let C := fun t => ∫ x in c..d,(deriv (deriv (fun y =>
      ψ t y*(physicalKSHeightSlope φ hφ t y-S (p t) t y))) x)^2
    Measurable C ∧ IntervalIntegrable C volume a b := by
  intro C
  let g : ℝ×ℝ → ℝ := fun q => (J ((q.1,p q.1),q.2))^2
  have gM : Measurable g := (hJ.comp
    ((measurable_fst.prodMk (hp.comp measurable_fst)).prodMk measurable_snd)).pow_const 2
  have cg (t : ℝ) : C t=∫ x,g (t,x) ∂volume.restrict (Ioc c d) := by
    dsimp only [C,g]
    simp_rw [jet]
    exact intervalIntegral.integral_of_le cd
  have cM : Measurable C := by
    rw [funext cg]
    exact (gM.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc c d))).measurable
  refine ⟨cM,(intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr ?_⟩
  apply Integrable.mono' (integrable_const (B^2*(d-c))) cM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have gcap : ∀ᵐ x ∂volume.restrict (Ioc c d),g (t,x)≤B^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    dsimp only [g]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      (cap t (Ioc_subset_Icc_self ht) x (Ioc_subset_Icc_self hx)) 2)
  have int : Integrable (fun x => g (t,x)) (volume.restrict (Ioc c d)) := by
    refine Integrable.mono' (integrable_const (B^2))
      ((gM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
    exact gcap.mono (fun x h => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact h)
  have up := integral_mono_ae int (integrable_const (B^2)) gcap
  have Z : 0≤∫ x,g (t,x) ∂volume.restrict (Ioc c d) := integral_nonneg (fun _ => sq_nonneg _)
  rw [Real.norm_eq_abs,cg,abs_of_nonneg Z]
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr cd),mul_comm] at up
  exact up

end KS.Stability
