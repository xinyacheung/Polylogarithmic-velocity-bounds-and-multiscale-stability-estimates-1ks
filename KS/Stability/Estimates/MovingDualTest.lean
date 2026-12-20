import KS.Stability.Estimates.MovingTestDiagonal
open Set Filter MeasureTheory
namespace KS.Stability
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem integrable_dual_test {a b : ℝ} (hab : a≤b) (F : ℝ → X →L[ℝ] ℝ)
    (hF : IntegrableOn F (Ioc a b)) (q : ℝ → X) (hq : Continuous q) :
    IntervalIntegrable (fun r => F r (q r)) volume a b := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hq.continuousOn
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  apply (hF.norm.mul_const C).mono'
  · exact (show Continuous (fun z : (X →L[ℝ] ℝ) × X => z.1 z.2) by fun_prop).comp_aestronglyMeasurable₂
      hF.aestronglyMeasurable hq.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr
    exact ((F r).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC r (mem_Icc_of_Ioc hr)) (norm_nonneg _))
theorem moving_dual_test (a b : ℝ) (hab : a≤b) (E F : ℝ → X →L[ℝ] ℝ)
    (hE : IntegrableOn E (Ioc a b)) (hF : IntegrableOn F (Ioc a b))
    (q dq : ℝ → X) (hq : ∀ t,HasDerivAt q (dq t) t) (hdq : Continuous dq)
    (hfixed : ∀ t ∈ Icc a b,∀ r ∈ Icc a b,∀ c ∈ ({q t,dq t} : Set X),
      E r c-E a c=∫ z in a..r,F z c) :
    E b (q b)-E a (q a)=∫ r in a..b,F r (q r)+E r (dq r) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have cq : Continuous q := continuous_iff_continuousAt.mpr (fun x => (hq x).continuousAt)
  have hd : Integrable dq μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hdq.intervalIntegrable ..)
  have prod : Integrable (fun z : ℝ × ℝ => F z.1 (dq z.2)) (μ.prod μ) :=
    hF.op_fst_snd (show Continuous (fun z : (X →L[ℝ] ℝ) × X => z.1 z.2) by fun_prop)
      ⟨1,fun v x => by simpa only [one_mul] using v.le_opNorm x⟩ hd
  have fund (A : X →L[ℝ] ℝ) (c d : ℝ) :
      A (q d)-A (q c)=∫ t in c..d,A (dq t) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => A.hasFDerivAt.comp_hasDerivAt t (hq t))
      ((A.continuous.comp hdq).intervalIntegrable ..)).symm
  apply moving_test_diagonal a b hab (fun r t => E r (q t)) (fun r t => E r (dq t))
    (fun r t => F r (q t)) (fun r t => F r (dq t)) prod
    (integrable_dual_test hab F hF _ continuous_const) (integrable_dual_test hab F hF q cq)
    (integrable_dual_test hab E hE dq hdq) (((E a).continuous.comp hdq).intervalIntegrable ..)
    (hfixed b ⟨hab,le_rfl⟩ b ⟨hab,le_rfl⟩ _ (by simp)) (fund (E a) a b)
  · exact Eventually.of_forall (fun r => fund (F r) r b)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    exact hfixed t (mem_Icc_of_Ioc ht) t (mem_Icc_of_Ioc ht) _ (by simp)
end KS.Stability