import KS.Stability.PhysicalSpace.LinearizedHeightCutoffTraces
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- Removal of the physical outer rectangle for any fixed integrable
spacetime mass or signed commutator density. -/
theorem davies_rectangle_limit {a c : ℝ} (hac : a ≤ c) (g : ℝ × ℝ → ℝ)
    (hg : Integrable g ((volume.restrict (Ioc a c)).prod (volume : Measure ℝ))) :
    let S := fun (n : ℕ) t => let R := (n : ℝ)+1
      ∫ x in -(3*R)..3*R, (physicalLinearizedHeightCutoff R x)^2 * g (t,x)
    (∀ n, IntervalIntegrable (S n) volume a c) ∧ Tendsto (fun n => ∫ t in a..c, S n t)
      atTop (𝓝 (∫ p, g p ∂((volume.restrict (Ioc a c)).prod (volume : Measure ℝ)))) := by
  intro S
  let μ := (volume.restrict (Ioc a c)).prod (volume : Measure ℝ)
  let χ (n : ℕ) := physicalLinearizedHeightCutoff ((n : ℝ)+1)
  let F (n : ℕ) (p : ℝ × ℝ) := (χ n p.2)^2*g p
  have hb (n : ℕ) (p : ℝ × ℝ) : ‖F n p‖ ≤ ‖g p‖ := by
    obtain ⟨hl,hu,_⟩ := physicalLinearizedHeightCutoff_geometry (R := (n : ℝ)+1) (by positivity) p.2
    change ‖(χ n p.2)^2*g p‖ ≤ ‖g p‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (show (χ n p.2)^2 ≤ 1 by
      simpa using pow_le_pow_left₀ hl hu 2) (norm_nonneg _)).trans_eq (one_mul _)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((physicalLinearizedHeightCutoff_smooth _).continuous.comp continuous_snd).pow 2).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  have hi (n : ℕ) : Integrable (F n) μ := hg.norm.mono' (hm n) (.of_forall (hb n))
  have he (n : ℕ) (t : ℝ) : S n t = ∫ x, F n (t,x) := by
    let R := (n : ℝ)+1
    have hR : 0 < R := by dsimp [R]; positivity
    change (∫ x in -(3*R)..3*R, F n (t,x)) = _
    rw [intervalIntegral.integral_of_le (by linarith : -(3*R) ≤ 3*R)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hout : 2*R < |x| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    have hz : χ n x = 0 := by simpa [χ,R] using (physicalLinearizedHeightCutoff_geometry hR x).2.2.2 hout 0
    simp [F,hz]
  refine ⟨fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr
    ((hi n).integral_prod_left.congr (.of_forall fun t => (he n t).symm)),?_⟩
  have H : Tendsto (fun n => ∫ p, F n p ∂μ) atTop (𝓝 (∫ p, g p ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun p => ‖g p‖) hm hg.norm (fun n => .of_forall (hb n))
    apply Eventually.of_forall
    intro p
    obtain ⟨N,hN⟩ := exists_nat_gt |p.2|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hon := (physicalLinearizedHeightCutoff_geometry (R := (n : ℝ)+1) (by positivity) p.2).2.2.1 (by linarith) 0
    simp [F,χ,show physicalLinearizedHeightCutoff ((n : ℝ)+1) p.2 = 1 by simpa using hon]
  apply H.congr' (.of_forall fun n => ?_)
  rw [integral_prod _ (hi n),intervalIntegral.integral_of_le hac]
  exact setIntegral_congr_fun measurableSet_Ioc (fun t _ => (he n t).symm)

end KS.Stability
