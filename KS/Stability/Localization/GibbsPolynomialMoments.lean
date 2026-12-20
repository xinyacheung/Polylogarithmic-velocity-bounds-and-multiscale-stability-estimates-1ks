import KS.Stability.Localization.RectangleWeightedMoment
open Set MeasureTheory Filter
open scoped ENNReal
namespace KS.Stability
/-- Each of the four physical bulk/ring integrands is integrable prior
to and after multiplying by the fixed temperature exponential. -/
theorem local_gibbs_polynomial_moments (a b l h : ℝ) (_ab : a≤b) (_lh : l≤h) (v χ B q d x : ℝ×ℝ→ℝ) :
    let R := Icc a b ×ˢ Icc l h
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    MemLp v 4 μ → ContinuousOn χ R → ContinuousOn B R → ContinuousOn q R → ContinuousOn d R → ContinuousOn x R →
    Integrable (fun z => χ z*(B z+(v z)^2/2)) μ ∧
    Integrable (fun z => χ z*((v z)^2/2*(B z+(v z)^2/2)+(v z)^3/3*(q z-v z))) μ ∧
    Integrable d μ ∧ Integrable (fun z => (v z)^2/2*d z+(v z)^3/3*x z) μ := by
  intro R μ vm cc cb cq cd cx
  have bx : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have ss : Ioc a b ×ˢ Ioc l h⊆R := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have ae : ∀ᵐ z ∂μ,z∈R := by dsimp only [μ]; rw [Measure.prod_restrict]; exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono ss
  have ib {f : ℝ×ℝ→ℝ} (cf : ContinuousOn f R) : Integrable f μ := by
    dsimp only [μ]; rw [Measure.prod_restrict]; exact (cf.integrableOn_compact bx).mono_set ss
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  let : IsFiniteMeasure (volume.restrict (Ioc l h)) := ⟨by simp⟩
  let : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have powI {f : ℝ×ℝ→ℝ} (cf : ContinuousOn f R) (n : ℕ) (hn : n≤4) : Integrable (fun z => f z*(v z)^n) μ := by
    have H := vm.mono_exponent (show (n:ℝ≥0∞)≤4 by exact_mod_cast hn)
    have I : Integrable (fun z => (v z)^n) μ := (H.integrable_norm_pow' (p:=n)).mono' (vm.aestronglyMeasurable.pow n)
      (Eventually.of_forall fun z => by rw [norm_pow])
    obtain ⟨K,bnd⟩ := bx.exists_bound_of_continuousOn cf
    exact I.bdd_mul (ib cf).aestronglyMeasurable (ae.mono bnd)
  refine ⟨?_,?_,ib cd,?_⟩
  · have H := (ib (cc.mul cb)).add (powI (cc.div_const 2) 2 (by decide))
    convert H using 1; ext z; simp only [Pi.mul_apply,Pi.add_apply]; ring
  · have H := (((powI ((cc.mul cb).div_const 2) 2 (by decide)).add (powI (cc.div_const 4) 4 le_rfl)).add
      (powI ((cc.mul cq).div_const 3) 3 (by decide))).sub (powI (cc.div_const 3) 4 le_rfl)
    convert H using 1; ext z; simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]; ring
  · have H := (powI (cd.div_const 2) 2 (by decide)).add (powI (cx.div_const 3) 3 (by decide))
    convert H using 1; ext z; simp only [Pi.add_apply]; ring
end KS.Stability
