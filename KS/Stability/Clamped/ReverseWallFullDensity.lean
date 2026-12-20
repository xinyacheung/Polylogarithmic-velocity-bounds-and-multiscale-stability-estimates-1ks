import KS.Stability.Clamped.ReverseWallActualCost

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The true wall derivative is measurable on the whole time slab. A globally
continuous extension is used only to form measurable difference quotients;
locally at each interior time it is exactly the original operator. -/
theorem fixed_cut_wall_force_measurable (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec T : ℝ) (hT : 0≤T)
    (hpos : ∀ t ∈ Icc 0 T,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc 0 T,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo 0 T,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    (U dU Z : ℝ → CellL2)
    (hU : AEStronglyMeasurable U (volume.restrict (Ioc 0 T)))
    (hjet : ∀ᵐ r ∂volume.restrict (Ioc 0 T),CellZeroTraceJet (U r) (dU r) (Z r)) :
    AEStronglyMeasurable (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z)
      (volume.restrict (Ioc 0 T)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc] at hU hjet ⊢
  obtain ⟨K,hj,he⟩ := fixed_cut_wall_continuous_extension lm lc dm dc 0 T hT hpos hsub q
  have hm (h : ℝ) : AEStronglyMeasurable
      (fun r => h⁻¹ • (K (r+h) (U r)-K r (U r))) (volume.restrict (Ioo 0 T)) := by
    have hp : AEStronglyMeasurable (fun r => K (r+h) (U r)) (volume.restrict (Ioo 0 T)) := hj.comp_aestronglyMeasurable
      (((continuous_id.add continuous_const).aestronglyMeasurable).prodMk hU)
    have hn := hj.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hU)
    exact (hp.sub hn).const_smul h⁻¹
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) hm
  filter_upwards [hjet,ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := T))] with r hr hs
  have hd := fixed_cut_wall_hasDerivAt lm lc dm dc vm vc em ec 0 T r hs hpos hsub hw q dq ddq hq hdq hr
  have hk : HasDerivAt (fun t => K t (U r))
      (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z r) r := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact he t ⟨ht.1.le,ht.2.le⟩ (U r)
  exact hk.tendsto_slope_zero_right

/-- A single compact-wall constant controls the actual density on ALL of
(0,T]. No distance to a chosen interior subwindow appears in the majorant. -/
theorem fixed_cut_wall_density_integrable (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec T : ℝ) (hT : 0≤T)
    (hpos : ∀ t ∈ Icc 0 T,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc 0 T,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo 0 T,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    (U dU Z Q : ℝ → CellL2)
    (hU : MemLp U 2 (volume.restrict (Ioc 0 T)))
    (hdU : MemLp dU 2 (volume.restrict (Ioc 0 T)))
    (hZ : MemLp Z 2 (volume.restrict (Ioc 0 T)))
    (hjet : ∀ᵐ r ∂volume.restrict (Ioc 0 T),CellZeroTraceJet (U r) (dU r) (Z r))
    (B : ℝ) (hB : ∀ r,‖Q r‖≤B)
    (hQ : ∀ v : CellL2,Continuous (fun t => inner ℝ v (Q t))) :
    IntegrableOn (fun r => inner ℝ
      (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z r) (Q r)) (Ioc 0 T) := by
  by_cases ht : T=0
  · subst T; simp
  have hf := fixed_cut_wall_force_measurable lm lc dm dc vm vc em ec T hT hpos hsub hw
    q dq ddq hq hdq U dU Z hU.aestronglyMeasurable hjet
  have hqm : AEStronglyMeasurable Q (volume.restrict (Ioc 0 T)) := by
    let : SecondCountableTopology CellL2 := cell_second_countable
    let : MeasurableSpace CellL2 := borel _
    let : BorelSpace CellL2 := ⟨rfl⟩
    exact (measurable_of_weak_continuous Q (fun v => by
      simpa only [real_inner_comm] using hQ v)).stronglyMeasurable.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun r => inner ℝ
      (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z r) (Q r))
        (volume.restrict (Ioc 0 T)) := hf.inner hqm
  obtain ⟨K,hK,hcoeff⟩ := wall_coefficient_bound lm lc dm dc vm vc em ec 0 T hpos
  let C := ‖coeffToCell‖*K
  have hC : 0≤C := mul_nonneg coeffToCell.opNorm_nonneg hK
  let : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hz := fixed_cut_curvature_memLp q dq ddq U dU Z _ hU hdU hZ
  have hi := ((MemLp.integrable (by norm_num : (1:ENNReal)≤2) hz).norm.const_mul C).mul_const B
  apply hi.mono' hm
  filter_upwards [hjet,ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))] with r hr hs
  have hc := zero_trace_jet_C1 (zero_trace_jet_mul hr q dq ddq hq hdq)
  have hh := wall_jet_D_bound lm lc dm dc vm vc em ec r K hK
    (hcoeff r ⟨hs.1.le,hs.2⟩) hc
  have hb : ‖fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z r‖ ≤
      C*‖fixedCutCurvature q dq ddq (U r) (dU r) (Z r)‖ := by
    exact (coeffToCell.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans (by dsimp only [C,fixedCutCurvature]; rw [mul_assoc]))
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul hb (hB r) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))

end KS.Stability


