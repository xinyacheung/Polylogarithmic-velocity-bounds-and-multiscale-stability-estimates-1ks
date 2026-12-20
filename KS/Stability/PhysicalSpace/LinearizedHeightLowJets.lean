import KS.Stability.PhysicalSpace.LinearizedHeightMeasurableTrueJets
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace KS.Stability

private theorem real_jet_slice_bound {v : ℝ → ℝ} (hv : Measurable v) (f : L2)
    (he : v =ᵐ[volume] fun x => (f x).re) :
    Integrable (fun x => v x^2) volume ∧ (∫ x, v x^2) ≤ ‖f‖^2 := by
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hn : ∀ᵐ x ∂volume, v x^2 ≤ ‖f x‖^2 := by
    filter_upwards [he] with x hx
    rw [hx, ← sq_abs (f x).re]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hi := hf.mono' (hv.pow_const 2).aestronglyMeasurable
    (hn.mono fun x hx => (Real.norm_of_nonneg (sq_nonneg (v x))).trans_le hx)
  exact ⟨hi,(integral_mono_ae hi hf hn).trans_eq (l2_norm_sq_eq_integral f).symm⟩

private theorem memLp_two_of_uniform_slices {ν : Measure ℝ} [IsFiniteMeasure ν]
    (v : ℝ × ℝ → ℝ) (hv : Measurable v) (K : ℝ)
    (hk : ∀ᵐ t ∂ν, Integrable (fun x => v (t,x)^2) volume ∧
      (∫ x, v (t,x)^2) ≤ K) :
    MemLp v 2 (ν.prod volume) := by
  apply (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
  let f := fun p => v p^2
  change Integrable f (ν.prod volume)
  apply (integrable_prod_iff (hv.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨hk.mono fun _ ht => ht.1,?_⟩
  have hm : AEStronglyMeasurable (fun t => ∫ x, ‖f (t,x)‖) ν :=
    ((hv.pow_const 2).norm).aestronglyMeasurable.integral_prod_right'
  apply (integrable_const K).mono' hm
  filter_upwards [hk] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [f,Real.norm_of_nonneg (sq_nonneg _)] using ht.2

/-- Only the value and first jet are controlled in L² through elapsed
zero by the continuous H¹ trace. The second jet is left to the energy. -/
theorem actual_positive_elapsed_low_jets_memLp (s T : ℝ≥0)
    (P : C(TimeInterval T,H1)) (c₀ : TimeInterval T)
    (Z : C(Ioc (0 : ℝ) (T : ℝ),H2)) (G : Fin 3 → ℝ × ℝ → ℝ)
    (hZ : ∀ r : Ioc (0 : ℝ) (T : ℝ),
      h2ToL2 (Z r) = h1D1 (P ⟨r,⟨r.property.1.le,r.property.2⟩⟩))
    (hGm : ∀ j, Measurable (G j))
    (hG : ∀ r : Ioc (0 : ℝ) (T : ℝ), ∀ x : ℝ,
      G 0 ((s : ℝ)+(r : ℝ),x) = (h1Representative (P ⟨r,⟨r.property.1.le,r.property.2⟩⟩) x).re ∧
      G 1 ((s : ℝ)+(r : ℝ),x) = (h2Representative0 (Z r) x).re ∧
      G 2 ((s : ℝ)+(r : ℝ),x) = (h2Representative1 (Z r) x).re) :
    let μ := ((volume : Measure ℝ).restrict (Ioc (s : ℝ) ((s : ℝ)+(c₀ : ℝ)))).prod volume
    MemLp (G 0) 2 μ ∧ MemLp (G 1) 2 μ := by
  dsimp only
  constructor
  · apply memLp_two_of_uniform_slices (G 0) (hGm 0) ((‖h1ToL2‖*‖P‖)^2)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let r : Ioc (0 : ℝ) (T : ℝ) := ⟨t-s,⟨by linarith [ht.1],by linarith [ht.2,c₀.property.2]⟩⟩
    let u : TimeInterval T := ⟨r,⟨r.property.1.le,r.property.2⟩⟩
    have htEq : (s : ℝ)+(r : ℝ) = t := by dsimp [r]; ring
    have he : (fun x => G 0 (t,x)) =ᵐ[volume] fun x => (h1ToL2 (P u) x).re := by
      filter_upwards [h1Representative_ae (P u)] with x hx
      have hh := (hG r x).1
      rw [htEq] at hh
      exact hh.trans (congrArg Complex.re hx)
    obtain ⟨hi,hb⟩ := real_jet_slice_bound ((hGm 0).comp (measurable_const.prodMk measurable_id)) (h1ToL2 (P u)) he
    exact ⟨hi,hb.trans (pow_le_pow_left₀ (norm_nonneg _)
      ((h1ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm P u) (norm_nonneg _))) 2)⟩
  · apply memLp_two_of_uniform_slices (G 1) (hGm 1) ((‖h1D1‖*‖P‖)^2)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let r : Ioc (0 : ℝ) (T : ℝ) := ⟨t-s,⟨by linarith [ht.1],by linarith [ht.2,c₀.property.2]⟩⟩
    let u : TimeInterval T := ⟨r,⟨r.property.1.le,r.property.2⟩⟩
    have htEq : (s : ℝ)+(r : ℝ) = t := by dsimp [r]; ring
    have hZu : h2ToL2 (Z r) = h1D1 (P u) := hZ r
    have he : (fun x => G 1 (t,x)) =ᵐ[volume] fun x => (h1D1 (P u) x).re := by
      filter_upwards [h2Representative0_ae (Z r)] with x hx
      have hh := (hG r x).2.1
      rw [htEq] at hh
      rw [hZu] at hx
      exact hh.trans (congrArg Complex.re hx)
    obtain ⟨hi,hb⟩ := real_jet_slice_bound ((hGm 1).comp (measurable_const.prodMk measurable_id)) (h1D1 (P u)) he
    exact ⟨hi,hb.trans (pow_le_pow_left₀ (norm_nonneg _)
      ((h1D1.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm P u) (norm_nonneg _))) 2)⟩


end KS.Stability