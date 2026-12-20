import KS.Stability.Localization.RectangleMemFourth
open Set MeasureTheory Filter
open scoped ENNReal
namespace KS.Stability
/-- Each polynomial in the true L4 representative up to degree four is
integrable against every genuine continuous compact-box test coefficient. -/
theorem local_rectangle_weighted_moment {a b l h : ℝ} (ab : a≤b) (lh : l≤h) (K : ℝ→ℝ→ℝ)
    (ck : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc l h)) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    ∀ (w : Lp ℝ 4 μ) (k : ℕ),0<k → k≤4 → Integrable (fun z : ℝ×ℝ => K z.1 z.2*(w z)^k) μ := by
  intro μ w k kp k4
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  let : IsFiniteMeasure (volume.restrict (Ioc l h)) := ⟨by simp⟩
  let : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have wk : MemLp (fun z => w z) k μ := (Lp.memLp w).mono_exponent (by exact_mod_cast k4)
  have ik : Integrable (fun z => (w z)^k) μ := (wk.integrable_norm_pow kp.ne').mono'
    ((Lp.stronglyMeasurable w).measurable.pow_const k).aestronglyMeasurable
    (Eventually.of_forall (fun z => le_of_eq (norm_pow (w z) k)))
  obtain ⟨K',cc,⟨D,_,cap⟩,eq⟩ := local_interaction_box_extension K ab lh ck
  have ki := (finite_HL_rectangle_integrals ab lh K ck).1
  apply ik.bdd_mul ki.aestronglyMeasurable (c:=D)
  dsimp only [μ]; rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  change |K z.1 z.2|≤D
  rw [←eq _ (mem_Icc_of_Ioc hz.1) _ (mem_Icc_of_Ioc hz.2)]
  exact cap _ _
end KS.Stability
