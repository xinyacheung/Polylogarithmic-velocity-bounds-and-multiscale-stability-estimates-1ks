import KS.Stability.PhysicalSpace.LinearizedHeightWeakJet
import Mathlib.MeasureTheory.Function.Holder

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KS.Stability

set_option maxHeartbeats 1200000

private noncomputable def weightMap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Ω → ℝ) (hc : MemLp c ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2) (hc.toLp c)

private noncomputable def pairMap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2

private theorem pairMap_weight_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Ω → ℝ) (hc : MemLp c ∞ μ) (f g : Lp ℝ 2 μ) :
    pairMap μ (weightMap μ c hc f) g = ∫ x, c x * f x * g x ∂μ := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  rw [pairMap, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [B.coeFn_holder (r := 2) (hc.toLp c) f, hc.coeFn_toLp] with x hx hx'
  change (weightMap μ c hc f x) * g x = _
  change (weightMap μ c hc f x) = (hc.toLp c x) * f x at hx
  rw [hx,hx']

private theorem transportedPairLimit {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} (M : E →L[ℝ] E) (P : E →L[ℝ] E →L[ℝ] ℝ)
    {u v : ι → E} {U V : E} (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun n => P (M (u n)) (v n)) l (𝓝 (P (M U) V)) := by
  have hM : Tendsto (fun n => M (u n)) l (𝓝 (M U)) := (M.continuous.tendsto U).comp hu
  exact (P.continuous₂.tendsto (M U,V)).comp (hM.prodMk_nhds hv)

/-- Continuity of the actual integral of a signed bounded coefficient
against two strongly converging L² jets, including mixed spatial orders. -/
theorem strong_jet_pairing {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {l : Filter ι} (c : Ω → ℝ) (hc : MemLp c ∞ μ)
    (u v : ι → Lp ℝ 2 μ) (U V : Lp ℝ 2 μ)
    (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun n => ∫ x, c x * (u n x) * (v n x) ∂μ) l
      (𝓝 (∫ x, c x * U x * V x ∂μ)) := by
  have h := transportedPairLimit (weightMap μ c hc) (pairMap μ) hu hv
  simpa only [pairMap_weight_eq] using h


private noncomputable def jetCoefficient (b A H m : ℝ) : Fin 6 → ℝ :=
  ![-Real.exp (-2*b), Real.exp (-2*b)*(4*A), Real.exp (-2*b)*(2*H-4*A^2),
    Real.exp (-2*b), Real.exp (-2*b)*(-2*A), Real.exp (-2*b)*m]

private def leftSlot : Fin 6 → Fin 3 := ![2,2,2,1,1,0]
private def rightSlot : Fin 6 → Fin 3 := ![2,1,0,1,0,0]

private theorem decomposeJet (b A H m : ℝ) (v : Fin 3 → ℝ) :
    linearizedHeightWeakJetDensity b A H m (v 0) (v 1) (v 2) =
      ∑ i : Fin 6, jetCoefficient b A H m i * v (leftSlot i) * v (rightSlot i) := by
  simp [Fin.sum_univ_succ,jetCoefficient,leftSlot,rightSlot,linearizedHeightWeakJetDensity]
  ring

theorem strong_weak_jet_density {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {l : Filter ι} (b A H m : Ω → ℝ)
    (hc : ∀ i, MemLp (fun x => jetCoefficient (b x) (A x) (H x) (m x) i) ∞ μ)
    (v : ι → Fin 3 → Lp ℝ 2 μ) (V : Fin 3 → Lp ℝ 2 μ)
    (hv : ∀ i, Tendsto (fun n => v n i) l (𝓝 (V i))) :
    let I := fun (w : Fin 3 → Lp ℝ 2 μ) => ∫ x,
      linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x) (w 0 x) (w 1 x) (w 2 x) ∂μ
    Tendsto (fun n => I (v n)) l (𝓝 (I V)) := by
  let c := fun (i : Fin 6) x => jetCoefficient (b x) (A x) (H x) (m x) i
  let J := fun (w : Fin 3 → Lp ℝ 2 μ) (i : Fin 6) =>
    ∫ x, c i x * w (leftSlot i) x * w (rightSlot i) x ∂μ
  have he (w : Fin 3 → Lp ℝ 2 μ) :
      (∫ x, linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x) (w 0 x) (w 1 x) (w 2 x) ∂μ) =
      ∑ i, J w i := by
    calc
      _ = ∫ x, ∑ i, c i x * w (leftSlot i) x * w (rightSlot i) x ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => decomposeJet _ _ _ _ (fun j => w j x))
      _ = _ := by
        apply integral_finsetSum
        intro i _
        exact memLp_one_iff_integrable.mp
          (((hc i).fun_mul (Lp.memLp (w (leftSlot i))) (r := 2)).fun_mul (Lp.memLp (w (rightSlot i))) (r := 1))
  dsimp only
  simp_rw [he]
  apply tendsto_finsetSum
  intro i _
  exact strong_jet_pairing μ (c i) (hc i) _ _ _ _ (hv (leftSlot i)) (hv (rightSlot i))


theorem bounded_weak_jet_limit {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {l : Filter ι} (b A H m : Ω → ℝ) (hb : Measurable b) (hA : Measurable A)
    (hH : Measurable H) (hm : Measurable m) (K : ℝ)
    (hK : ∀ᵐ x ∂μ, |b x| ≤ K ∧ |A x| ≤ K ∧ |H x| ≤ K ∧ |m x| ≤ K)
    (v : ι → Fin 3 → Lp ℝ 2 μ) (V : Fin 3 → Lp ℝ 2 μ)
    (hv : ∀ i, Tendsto (fun n => v n i) l (𝓝 (V i))) :
    let I := fun (w : Fin 3 → Lp ℝ 2 μ) => ∫ x,
      linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x) (w 0 x) (w 1 x) (w 2 x) ∂μ
    Tendsto (fun n => I (v n)) l (𝓝 (I V)) := by
  have hE : MemLp (fun x => Real.exp (-2*b x)) ∞ μ := by
    have hme : Measurable (fun x => Real.exp (-2*b x)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hb)
    apply memLp_top_of_bound hme.aestronglyMeasurable (Real.exp (2*K))
    filter_upwards [hK] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx.1).1])
  have hA' := memLp_top_of_bound hA.aestronglyMeasurable K (hK.mono fun x hx => hx.2.1)
  have hH' := memLp_top_of_bound hH.aestronglyMeasurable K (hK.mono fun x hx => hx.2.2.1)
  have hm' := memLp_top_of_bound hm.aestronglyMeasurable K (hK.mono fun x hx => hx.2.2.2)
  refine strong_weak_jet_density μ b A H m ?_ v V hv
  intro i
  fin_cases i <;> simp only [jetCoefficient]
  · exact hE.neg
  · exact hE.fun_mul (hA'.const_mul 4)
  · have hAsq : MemLp (fun x => A x ^ 2) ∞ μ := by simpa only [sq] using hA'.fun_mul (r := ∞) hA'
    exact hE.fun_mul ((hH'.const_mul 2).sub (hAsq.const_mul 4))
  · exact hE
  · exact hE.fun_mul (hA'.const_mul (-2))
  · exact hE.fun_mul hm'


/-- Convert squared spatial errors of the supplied representatives directly to strong convergence. -/
theorem toLp_of_sq_error {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {l : Filter ι} (u : ι → Ω → ℝ) (U : Ω → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hU : MemLp U 2 μ)
    (he : ∀ η > 0, ∀ᶠ i in l, (∫ x, (u i x - U x)^2 ∂μ) ≤ η^2) :
    Tendsto (fun i => (hu i).toLp (u i)) l (𝓝 (hU.toLp U)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [he (ε/2) (half_pos hε)] with i hi
  let D := (hu i).toLp (u i) - hU.toLp U
  have hnorm : ‖D‖^2 = ∫ x, (D x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp only [Real.inner_apply, sq]
  have hsq : ‖D‖^2 = ∫ x, (u i x-U x)^2 ∂μ := by
    rw [hnorm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hu i).toLp (u i)) (hU.toLp U),
      (hu i).coeFn_toLp, hU.coeFn_toLp] with x hx hx₁ hx₂
    change D x = (hu i).toLp (u i) x - hU.toLp U x at hx
    rw [hx,hx₁,hx₂]
  rw [← hsq] at hi
  rw [dist_eq_norm]
  change ‖D‖ < ε
  nlinarith [sq_nonneg (‖D‖-ε/2), norm_nonneg D, half_pos hε]


theorem weak_jet_limit_of_sq_error {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {l : Filter ι} (b A H m : Ω → ℝ) (hb : Measurable b) (hA : Measurable A)
    (hH : Measurable H) (hm : Measurable m) (K : ℝ)
    (hK : ∀ᵐ x ∂μ, |b x| ≤ K ∧ |A x| ≤ K ∧ |H x| ≤ K ∧ |m x| ≤ K)
    (v : ι → Fin 3 → Ω → ℝ) (V : Fin 3 → Ω → ℝ)
    (hv : ∀ n j, MemLp (v n j) 2 μ) (hV : ∀ j, MemLp (V j) 2 μ)
    (he : ∀ j, ∀ η > 0, ∀ᶠ n in l, (∫ x, (v n j x - V j x)^2 ∂μ) ≤ η^2) :
    let I := fun (w : Fin 3 → Ω → ℝ) => ∫ x,
      linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x) (w 0 x) (w 1 x) (w 2 x) ∂μ
    Tendsto (fun n => I (v n)) l (𝓝 (I V)) := by
  have hr (w : Fin 3 → Ω → ℝ) (hw : ∀ j, MemLp (w j) 2 μ) :
      (∫ x, linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x)
        ((hw 0).toLp (w 0) x) ((hw 1).toLp (w 1) x) ((hw 2).toLp (w 2) x) ∂μ) =
      ∫ x, linearizedHeightWeakJetDensity (b x) (A x) (H x) (m x) (w 0 x) (w 1 x) (w 2 x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [(hw 0).coeFn_toLp, (hw 1).coeFn_toLp, (hw 2).coeFn_toLp] with x h₀ h₁ h₂
    rw [h₀,h₁,h₂]
  have h := bounded_weak_jet_limit μ b A H m hb hA hH hm K hK
    (fun n j => (hv n j).toLp (v n j)) (fun j => (hV j).toLp (V j))
    (fun j => toLp_of_sq_error μ (fun n => v n j) (V j) (fun n => hv n j) (hV j) (he j))
  dsimp only at h ⊢
  rw [← hr V hV]
  exact h.congr (fun n => hr (v n) (hv n))


end KS.Stability
