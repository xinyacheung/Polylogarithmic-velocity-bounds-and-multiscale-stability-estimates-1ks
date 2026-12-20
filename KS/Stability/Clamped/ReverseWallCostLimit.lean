import KS.Stability.Clamped.ReverseWallCostData
import KS.Stability.JointWalls.WallCostLimit
import KS.Stability.Clamped.ReverseWallSOT
import KS.Stability.Estimates.WeakPathMeasurable

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Strong measurability for the actual fixed-reference-cutoff cost. A compact
positive nested wall family gives joint SOT continuity. The auxiliary time
clamp is removed on the actual integration slab before asserting this result. -/
theorem fixed_cut_wall_cost_measurable (lm lc dm dc : C(ℝ,ℝ))
    (A B a b : ℝ) (hAa : A<a) (hab : a≤b) (hbB : b<B)
    (hpos : ∀ t ∈ Icc A B,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc A B,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (q : C(ℝ,ℝ)) (U Q : ℝ → CellL2)
    (hU : AEStronglyMeasurable U (volume.restrict (Ioc a b)))
    (hQ : ∀ v : CellL2,Continuous (fun t => inner ℝ v (Q t)))
    (h : ℝ) (hh : 0<h) (hhB : h<B-b) :
    AEStronglyMeasurable (fun r => inner ℝ
      (h⁻¹ • ((fixedCutWallOperator lm lc dm dc q (r+h)-
        fixedCutWallOperator lm lc dm dc q r) (U r))) (Q (r+h)))
      (volume.restrict (Ioc a b)) := by
  obtain ⟨K,hj,he⟩ := fixed_cut_wall_continuous_extension lm lc dm dc A B
    ((hAa.le.trans hab).trans hbB.le) hpos hsub q
  let μ := volume.restrict (Ioc a b)
  have hplus : AEStronglyMeasurable (fun r => K (r+h) (U r)) μ :=
    hj.comp_aestronglyMeasurable
      (((continuous_id.add continuous_const).aestronglyMeasurable).prodMk hU)
  have hnow : AEStronglyMeasurable (fun r => K r (U r)) μ :=
    hj.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hU)
  have hq : AEStronglyMeasurable (fun r => Q (r+h)) μ := by
    let : SecondCountableTopology CellL2 := cell_second_countable
    let : MeasurableSpace CellL2 := borel _
    let : BorelSpace CellL2 := ⟨rfl⟩
    have hqm : Measurable Q := measurable_of_weak_continuous Q (fun v => by
      simpa only [real_inner_comm] using hQ v)
    exact (hqm.comp (continuous_id.add continuous_const).measurable).stronglyMeasurable.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun r => inner ℝ
      (h⁻¹ • (K (r+h) (U r)-K r (U r))) (Q (r+h))) μ :=
    ((hplus.sub hnow).const_smul h⁻¹).inner hq
  apply hm.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr
  have hr' : r ∈ Icc A B := ⟨hAa.le.trans hr.1.le,hr.2.trans hbB.le⟩
  have hh' : r+h ∈ Icc A B := by constructor <;> linarith [hr'.1,hr.2]
  rw [he (r+h) hh',he r hr']
  rfl

/-- Full fixed-slab cost limit: the actual frozen child slice U(r) is paired
with the actual opposite slice Q(r+h). The hder, hbound and measurability
premises are discharged here from the genuine jet and wall interfaces. -/
theorem fixed_cut_actual_wall_cost_limit (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec A B a b : ℝ) (hAa : A<a) (hab : a≤b) (hbB : b<B)
    (hpos : ∀ t ∈ Icc A B,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc A B,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo A B,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    (U dU Z Q : ℝ → CellL2)
    (hU : MemLp U 2 (volume.restrict (Ioc a b)))
    (hdU : MemLp dU 2 (volume.restrict (Ioc a b)))
    (hZ : MemLp Z 2 (volume.restrict (Ioc a b)))
    (hjet : ∀ᵐ r ∂volume.restrict (Ioc a b),CellZeroTraceJet (U r) (dU r) (Z r))
    (K : ℝ) (hK : ∀ r,‖Q r‖≤K)
    (hQ : ∀ v : CellL2,Continuous (fun t => inner ℝ v (Q t))) :
    Tendsto (fun h : ℝ => h⁻¹*(∫ r in a..b,inner ℝ
      ((fixedCutWallOperator lm lc dm dc q (r+h)-
        fixedCutWallOperator lm lc dm dc q r) (U r)) (Q (r+h)))) (𝓝[>] 0)
      (𝓝 (∫ r in a..b,inner ℝ
        (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z r) (Q r))) := by
  obtain ⟨C,hC,hi,hbound,hder⟩ := wall_difference_data lm lc dm dc vm vc em ec A B a b
    hAa hbB hpos hsub hw q dq ddq hq hdq U dU Z hU hdU hZ hjet
  let bound := fun r => C*‖fixedCutCurvature q dq ddq (U r) (dU r) (Z r)‖
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0,AEStronglyMeasurable (fun r => inner ℝ
      (h⁻¹ • ((fixedCutWallOperator lm lc dm dc q (r+h)-
        fixedCutWallOperator lm lc dm dc q r) (U r))) (Q (r+h)))
        (volume.restrict (Ioc a b)) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hbB)] with h hh
    exact fixed_cut_wall_cost_measurable lm lc dm dc A B a b hAa hab hbB hpos hsub q U Q
      hU.aestronglyMeasurable hQ h hh.1 hh.2
  exact wall_cost_limit U Q
    (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z)
    (fixedCutWallOperator lm lc dm dc q) a b K hab bound hK hi hQ he
    (wall_bound_eventually U _ bound a b (B-b) (sub_pos.mpr hbB) hbound) hder

end KS.Stability



