import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.NormNum
import KS.Stability.PhysicalSpace.LinearizedHeightH3Tail
import KS.Stability.PhysicalSpace.LinearizedHeightKernelL2
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionDrift

open MeasureTheory Filter
open scoped Topology

namespace KS.Stability

private def shift : C(ℝ, C(ℝ, ℝ)) :=
  (⟨fun p : ℝ × ℝ => p.2 - p.1, continuous_snd.sub continuous_fst⟩ : C(ℝ × ℝ, ℝ)).curry

private theorem shift_preserves (y : ℝ) : MeasurePreserving (shift y) volume volume := by
  change MeasurePreserving (fun x : ℝ => x-y) volume volume
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-y)

/-- Every continuous compact family of L² profiles has a uniform translation modulus. -/
theorem compact_L2_translation {ι E : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [NormedAddCommGroup E] (F : C(ι, Lp E 2 (volume : Measure ℝ))) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y : ℝ, |y| < δ → ∀ t,
      ‖Lp.compMeasurePreserving (shift y) (shift_preserves y) (F t) - F t‖ < η := by
  let G : C(ℝ × ι, Lp E 2 (volume : Measure ℝ)) :=
    ⟨fun p => Lp.compMeasurePreserving (shift p.1) (shift_preserves p.1) (F p.2),
      (F.continuous.comp continuous_snd).compMeasurePreservingLp
        (shift.continuous.comp continuous_fst) (fun p => shift_preserves p.1) (by norm_num)⟩
  have hzero (t : ι) : G (0,t) = F t := by
    change Lp.compMeasurePreserving (fun x : ℝ => x-0) _ (F t) = F t
    simp only [sub_zero]
    exact Lp.compMeasurePreserving_id_apply (F t)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (G.curry.continuousAt (x := 0)) η hη
  refine ⟨δ,hδ,fun y hy t => ?_⟩
  have h := hd (x := y) (by simpa only [Real.dist_eq, sub_zero] using hy)
  have he := (ContinuousMap.dist_apply_le_dist (f := G.curry y) (g := G.curry 0) t).trans_lt h
  change dist (G (y,t)) (G (0,t)) < η at he
  rw [hzero, dist_eq_norm] at he
  exact he


theorem compact_L2_average {ι E : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : C(ι, Lp E 2 (volume : Measure ℝ))) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∀ᵐ y ∂ν, |y| < δ) → ∀ t,
      Integrable (fun y => Lp.compMeasurePreserving (shift y) (shift_preserves y) (F t) - F t) ν ∧
      ‖∫ y, Lp.compMeasurePreserving (shift y) (shift_preserves y) (F t) - F t ∂ν‖ < η := by
  obtain ⟨δ,hδ,hd⟩ := compact_L2_translation F (half_pos hη)
  refine ⟨δ,hδ,fun ν _ hs t => ?_⟩
  have hb : ∀ᵐ y ∂ν, ‖Lp.compMeasurePreserving (shift y) (shift_preserves y) (F t) - F t‖ ≤ η / 2 := by
    filter_upwards [hs] with y hy
    exact (hd y hy t).le
  have h := norm_integral_le_of_norm_le_const hb
  have hc : Continuous (fun y => Lp.compMeasurePreserving (shift y) (shift_preserves y) (F t) - F t) :=
    (continuous_const.compMeasurePreservingLp shift.continuous shift_preserves (by norm_num)).sub continuous_const
  refine ⟨(integrable_const (η/2)).mono' hc.aestronglyMeasurable hb, ?_⟩
  exact (show _ ≤ η/2 by simpa using h).trans_lt (half_lt_self hη)


open scoped NNReal

set_option maxHeartbeats 800000 in
/-- In particular the second weak derivative of the actual primitive has a
uniform L² translation modulus on every closed positive elapsed tail. -/
theorem actual_second_jet_translation (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T d : ℝ≥0) (hd : 0 < d)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    ∃ Z : C(Set.Icc (d : ℝ) (T : ℝ), H2),
      (∀ t, h2ToL2 (Z t) = h1D1 (P (includeTimeIntervalFrom d T t))) ∧
      ∀ η > 0, ∃ δ > 0, ∀ y : ℝ, |y| < δ → ∀ t,
        ‖Lp.compMeasurePreserving (shift y) (shift_preserves y) (h2D1 (Z t)) - h2D1 (Z t)‖ < η := by
  obtain ⟨_, Z, _, _, hZ⟩ := hP.exists_H3_primitive_tail φ₀ hφ s T d hd P₀ P
  refine ⟨Z,hZ,fun η hη => ?_⟩
  let F : C(Set.Icc (d : ℝ) (T : ℝ), L2) := ⟨fun t => h2D1 (Z t), h2D1.continuous.comp Z.continuous⟩
  exact compact_L2_translation F hη


theorem real_displacement_L2 (g : L2) (y : ℝ) :
    let D := Lp.compMeasurePreserving (shift y) (shift_preserves y) g - g
    let f := fun x => (g (x-y)).re - (g x).re
    Integrable (fun x => f x ^ 2) volume ∧ (∫ x, f x ^ 2) ≤ ‖D‖ ^ 2 := by
  dsimp only
  let D := Lp.compMeasurePreserving (shift y) (shift_preserves y) g - g
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable D)).mp (Lp.memLp D)
  have he : ∀ᵐ x ∂volume, ((g (x-y)).re - (g x).re)^2 ≤ ‖D x‖^2 := by
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (shift y) (shift_preserves y) g) g,
      Lp.coeFn_compMeasurePreserving g (shift_preserves y)] with x hx hx'
    change D x = _ - _ at hx
    rw [hx,hx']
    change ((g (x-y)).re - (g x).re)^2 ≤ ‖g (x-y) - g x‖^2
    rw [← Complex.sub_re, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hm := Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable g).measurable
  have hm' := ((hm.comp (measurable_id.sub_const y)).sub hm).pow_const 2
  have hf := hi.mono' hm'.aestronglyMeasurable (he.mono (fun x hx => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx))
  exact ⟨hf,(integral_mono_ae hf hi he).trans_eq (l2_norm_sq_eq_integral D).symm⟩


/-- Scalar spatial representatives used by the regularized height, for an
arbitrary continuous compact family of genuine complex L² classes. -/
theorem real_compact_kernel_error {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (F : C(ι,L2)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∀ᵐ y ∂ν, |y| < δ) → ∀ t,
      let W := fun x => ∫ y, (F t (x-y)).re - (F t x).re ∂ν
      Integrable (fun x => (W x)^2) volume ∧ (∫ x, (W x)^2) ≤ η^2 := by
  obtain ⟨δ,hδ,hd⟩ := compact_L2_translation F hη
  refine ⟨δ,hδ,fun ν _ hs t => ?_⟩
  let g := F t
  let f := fun p : ℝ × ℝ => (g (p.1-p.2)).re - (g p.1).re
  let G := fun p => (f p)^2
  have hr := Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable g).measurable
  have hm : Measurable f := (hr.comp (measurable_fst.sub measurable_snd)).sub (hr.comp measurable_fst)
  have hb : ∀ᵐ y ∂ν, (∫ x, G (x,y)) ≤ η^2 := by
    filter_upwards [hs] with y hy
    exact (real_displacement_L2 g y).2.trans
      (pow_le_pow_left₀ (norm_nonneg _) (hd y hy t).le 2)
  have hi : Integrable (fun y => ∫ x, G (x,y)) ν := by
    have hh := ((hm.pow_const 2).comp measurable_swap).aestronglyMeasurable
      (μ := ν.prod (volume : Measure ℝ))
    apply (integrable_const (η^2)).mono' hh.integral_prod_right'
    filter_upwards [hb] with y hy
    change ‖∫ x, (f (x,y))^2‖ ≤ η^2
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => sq_nonneg (f (x,y))))]
    exact hy
  have hG : Integrable G ((volume : Measure ℝ).prod ν) := by
    apply (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun y => (real_displacement_L2 g y).1, ?_⟩
    have he : (fun y => ∫ x, ‖(f (x,y))^2‖) = fun y => ∫ x, G (x,y) := by
      funext y
      exact integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (sq_nonneg _))
    rw [he]
    exact hi
  obtain ⟨hI,hcap⟩ := real_square_integral_average_bound ν f hm hG
  refine ⟨hI,hcap.trans ?_⟩
  rw [probReal_univ, one_mul, integral_prod_symm _ hG]
  exact (integral_mono_ae hi (integrable_const (η^2)) hb).trans_eq (by simp)


theorem centered_test_displacement (ρ : Schwartz) (hp : ∀ r, 0 ≤ (ρ r).re)
    (hr : ∀ r, (ρ r).im = 0) (hmass : (∫ r, (ρ r).re) = 1) (g : L2) (x : ℝ) :
    (∫ y, (g (x-y)).re - (g x).re ∂centeredHeightKernelMeasure ρ) =
      (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) g).re - (g x).re := by
  have hmap := Measure.measurePreserving_sub_left (volume : Measure ℝ) x
  have he := (MeasurableEquiv.subLeft x).measurableEmbedding
  have hρ' : Integrable (fun y => (ρ (x-y)).re) volume :=
    hmap.integrable_comp_of_integrable ρ.integrable.re
  have hmass' : (∫ y, (ρ (x-y)).re) = 1 :=
    (hmap.integral_comp he (fun r => (ρ r).re)).trans hmass
  obtain ⟨hi,hval⟩ := real_centeredHeightSlope_eq_integral ρ x g hr
  rw [hval]
  unfold centeredHeightKernelMeasure
  have hm : Measurable (fun r => ENNReal.ofReal (ρ r).re) :=
    (Complex.continuous_re.comp ρ.continuous).measurable.ennreal_ofReal
  refine (integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure ℝ)) hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    (fun y => (g (x-y)).re - (g x).re)).trans ?_
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  let F := fun y : ℝ => (ρ (x-y)).re * ((g y).re - (g x).re)
  have hc := hmap.integral_comp he F
  change (∫ y, (ρ y).re * ((g (x-y)).re - (g x).re)) = _
  calc
    _ = ∫ y, F (x-y) := by simp [F]
    _ = ∫ y, F y := hc
    _ = _ := by
      simp only [F,mul_sub]
      rw [integral_sub hi (hρ'.mul_const _), integral_mul_const, hmass', one_mul]


theorem compact_centered_tests {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (F : C(ι,L2)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (ρ : Schwartz) (ε : ℝ), ε < δ →
      (∀ r, 0 ≤ (ρ r).re) → (∀ r, (ρ r).im = 0) → (∫ r, (ρ r).re) = 1 →
      (∀ r, ε < |r| → (ρ r).re = 0) → ∀ t,
      let D := fun x => (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (F t)).re - (F t x).re
      Integrable (fun x => (D x)^2) volume ∧ (∫ x, (D x)^2) ≤ η^2 := by
  obtain ⟨δ,hδ,hd⟩ := real_compact_kernel_error F hη
  refine ⟨δ,hδ,fun ρ ε hε hp hr hmass hs t => ?_⟩
  let ν := centeredHeightKernelMeasure ρ
  let : IsProbabilityMeasure ν := centeredHeightKernelMeasure_probability ρ hp hmass
  have h := hd ν ((centeredHeightKernelMeasure_ae_radius ρ hs).mono fun y hy => hy.trans_lt hε) t
  simpa only [ν,centered_test_displacement ρ hp hr hmass] using h


end KS.Stability
