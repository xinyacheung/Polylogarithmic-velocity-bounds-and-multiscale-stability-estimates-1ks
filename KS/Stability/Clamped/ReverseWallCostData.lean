import KS.Stability.Clamped.ReverseWallDifference
import KS.Stability.Estimates.StrongWeakPairing

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The actual differential of the moving wall operator on the frozen child
slice at r. Zc is the full cutoff curvature, not the uncut leading term. -/
noncomputable def fixedCutWallForce (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec : ℝ) (q dq ddq : C(ℝ,ℝ))
    (U dU Z : ℝ → CellL2) (r : ℝ) : CellL2 :=
  coeffToCell (wallJetProfileD lm lc dm dc vm vc em ec
    (fixedCutCurvature q dq ddq (U r) (dU r) (Z r)) r)

/-- The h-bound and h-derivative hypotheses for the cost limit are proved on
one full-measure set. The same positive h₀=B-b works for every r in (a,b]. -/
theorem wall_difference_data (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec A B a b : ℝ) (hAa : A<a) (hbB : b<B)
    (hpos : ∀ t ∈ Icc A B,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc A B,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo A B,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    (U dU Z : ℝ → CellL2)
    (hU : MemLp U 2 (volume.restrict (Ioc a b)))
    (hdU : MemLp dU 2 (volume.restrict (Ioc a b)))
    (hZ : MemLp Z 2 (volume.restrict (Ioc a b)))
    (hjet : ∀ᵐ r ∂volume.restrict (Ioc a b),CellZeroTraceJet (U r) (dU r) (Z r)) :
    ∃ C : ℝ,0≤C ∧
      IntegrableOn (fun r => C*‖fixedCutCurvature q dq ddq (U r) (dU r) (Z r)‖) (Ioc a b) ∧
      (∀ᵐ r ∂volume.restrict (Ioc a b),∀ h : ℝ,0<h → h<B-b →
        ‖h⁻¹ • ((fixedCutWallOperator lm lc dm dc q (r+h)-
          fixedCutWallOperator lm lc dm dc q r) (U r))‖ ≤
            C*‖fixedCutCurvature q dq ddq (U r) (dU r) (Z r)‖) ∧
      (∀ᵐ r ∂volume.restrict (Ioc a b),Tendsto
        (fun h : ℝ => h⁻¹ • ((fixedCutWallOperator lm lc dm dc q (r+h)-
          fixedCutWallOperator lm lc dm dc q r) (U r))) (𝓝[>] 0)
        (𝓝 (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z r))) := by
  obtain ⟨C,hC,HC⟩ := fixed_cut_wall_difference_bound lm lc dm dc vm vc em ec A B hpos hsub hw
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  have hcurv := fixed_cut_curvature_memLp q dq ddq U dU Z _ hU hdU hZ
  have hi := (MemLp.integrable (by norm_num : (1:ENNReal) ≤ 2) hcurv).norm.const_mul C
  refine ⟨C,hC,hi,?_,?_⟩
  · filter_upwards [hjet,ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr hs
    intro h hh hhB
    have hrt : r ∈ Ioo A B := ⟨hAa.trans hs.1,hs.2.trans_lt hbB⟩
    have hut : r+h ∈ Ioo A B := by
      constructor
      · linarith only [hrt.1,hh]
      · linarith only [hs.2,hhB]
    have H := HC q dq ddq hq hdq (U r) (dU r) (Z r) hr r hrt (r+h) hut
    simpa only [add_sub_cancel_left] using H
  · filter_upwards [hjet,ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr hs
    have hrt : r ∈ Ioo A B := ⟨hAa.trans hs.1,hs.2.trans_lt hbB⟩
    have HD := fixed_cut_wall_hasDerivAt lm lc dm dc vm vc em ec A B r hrt hpos hsub hw
      q dq ddq hq hdq hr
    exact HD.tendsto_slope_zero_right

/-- Reorders only the already common full-measure bound, yielding exactly the
right-neighborhood hypothesis needed by dominated convergence. -/
theorem wall_bound_eventually (U : ℝ → CellL2)
    (M : ℝ → CellL2 →L[ℝ] CellL2) (bound : ℝ → ℝ)
    (a b δ : ℝ) (hδ : 0<δ)
    (hb : ∀ᵐ r ∂volume.restrict (Ioc a b),∀ h : ℝ,0<h → h<δ →
      ‖h⁻¹ • ((M (r+h)-M r) (U r))‖ ≤ bound r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,∀ᵐ r ∂volume.restrict (Ioc a b),
      ‖h⁻¹ • ((M (r+h)-M r) (U r))‖ ≤ bound r := by
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  exact hb.mono (fun r hr => hr h hh.1 hh.2)

/-- The scalar cost limit keeps the opposite trajectory at r+h. Only its weak
continuity is used; strong convergence occurs on the moving-wall side. -/
theorem wall_difference_pairing_ae (U Q D : ℝ → CellL2)
    (M : ℝ → CellL2 →L[ℝ] CellL2) (a b K : ℝ)
    (hQ : ∀ v : CellL2,Continuous (fun t => inner ℝ v (Q t)))
    (hK : ∀ t,‖Q t‖≤K)
    (hder : ∀ᵐ r ∂volume.restrict (Ioc a b),Tendsto
      (fun h : ℝ => h⁻¹ • ((M (r+h)-M r) (U r))) (𝓝[>] 0) (𝓝 (D r))) :
    ∀ᵐ r ∂volume.restrict (Ioc a b),Tendsto
      (fun h : ℝ => inner ℝ (h⁻¹ • ((M (r+h)-M r) (U r))) (Q (r+h)))
      (𝓝[>] 0) (𝓝 (inner ℝ (D r) (Q r))) := by
  filter_upwards [hder] with r hr
  apply strong_weak_pairing K hr _ (Eventually.of_forall (fun h => hK (r+h)))
  intro v
  have H : Tendsto (fun h : ℝ => r+h) (𝓝[>] 0) (𝓝 r) := by
    have H0 : Tendsto (fun h : ℝ => r+h) (𝓝 0) (𝓝 (r+0)) := tendsto_const_nhds.add tendsto_id
    simpa only [add_zero] using H0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  exact ((hQ v).tendsto r).comp H

/-- The actual forward path supplies all L² fields and the common zero-jet set
on every physical subslab. There is no separate solution or selected time slice. -/
theorem actual_forward_wall_jet_inputs {T : ℝ≥0} {φ : H1}
    {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ} {l d : C(TimeInterval T,ℝ)}
    {v e M : ℝ} {f : CellL2} (W : ClampedEvolution φ hφ s l d v e M f)
    (a b : ℝ) (ha : 0≤a) (hb : b≤T.val) :
    let U := fun r => W.path (projIcc 0 T.val T.property r)
    let dU := fun r => cellVolterra (W.curvature r)
    MemLp U 2 (volume.restrict (Ioc a b)) ∧
      MemLp dU 2 (volume.restrict (Ioc a b)) ∧
      MemLp (fun r => W.curvature r) 2 (volume.restrict (Ioc a b)) ∧
      (∀ᵐ r ∂volume.restrict (Ioc a b),CellZeroTraceJet (U r) (dU r) (W.curvature r)) := by
  intro U dU
  have hμ : volume.restrict (Ioc a b) ≤ timeMeasure T :=
    Measure.restrict_mono_set (μ := volume) (Ioc_subset_Ioc ha hb)
  have hdU := cellVolterra.comp_memLp W.curvature
  have hU := (cellVolterra.comp_memLp' hdU).ae_eq (clamped_curvature_double_volterra W)
  exact ⟨hU.mono_measure hμ,hdU.mono_measure hμ,(Lp.memLp W.curvature).mono_measure hμ,
    ae_mono hμ (clamped_curvature_zero_trace_jet W)⟩

/-- The opposite test is the ACTUAL physical reverse path, extended only by
clamping time to its original slab. This keeps Q(r+h), its weak continuity,
and its genuine terminal-norm bound, without a strong continuity hypothesis. -/
theorem actual_reverse_wall_cost_inputs {T : ℝ≥0} {φ : H1}
    {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ} {l d : C(TimeInterval T,ℝ)}
    {v e M : ℝ} {g : CellL2} (W : ReverseClampedEvolution φ hφ s l d v e M g) :
    let Q := fun r => W.physicalPath (projIcc 0 T.val T.property r)
    (∀ x : CellL2,Continuous (fun r => inner ℝ x (Q r))) ∧
      (∀ r,‖Q r‖≤Real.sqrt (Real.exp (max (1+M) 0*T.val)*‖g‖^2)) := by
  intro Q
  constructor
  · intro x
    have H := (W.physical_weakContinuous x).comp (continuous_projIcc (h := T.property))
    change Continuous (fun r => inner ℝ (Q r) x) at H
    apply H.congr
    intro r
    exact real_inner_comm _ _
  · intro r
    let t := projIcc 0 T.val T.property r
    have ha : 0≤T.val-t.val := sub_nonneg.mpr t.property.2
    have hb : T.val-t.val≤T.val := sub_le_self _ t.property.1
    have he : (1+M)*(T.val-t.val)≤max (1+M) 0*T.val :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha).trans
        (mul_le_mul_of_nonneg_left hb (le_max_right _ _))
    exact (W.physical_bound t).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (sq_nonneg _)))

end KS.Stability


