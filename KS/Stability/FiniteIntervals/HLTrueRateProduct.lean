import KS.Stability.FiniteIntervals.HLReversePrefixTrace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The clamped energy is locally bounded on the entire closed time cell,
including weak end traces. Hence any integrable rate has an integrable
product with the actual weighted energy, independently of quantitative caps. -/
theorem finite_HL_true_rate_product {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {T : ℝ≥0} {n : ℕ} {M : ℝ} {f : CellL2} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (s left width v e : ℝ)
    (W : ReverseClampedEvolution φ hφ s (affineWall T left v) (affineWall T width e) v e M f)
    (sp : 0<s) (wide : ∀ t : TimeInterval T,0<affineWall T width e t)
    (rate : ℝ → ℝ) (ir : IntervalIntegrable rate volume 0 T.val) :
    let θ:=projIcc 0 T.val T.property
    let q:=actualAncestorReverseWeight j s T.val left width v e
    let E:=fun r=>roughCellPair (fun y=>q (r,y)) (W.agePath (θ r)) (W.agePath (θ r))
    IntervalIntegrable (fun r=>rate r*E r) volume 0 T.val := by
  intro θ q E
  obtain ⟨⟨U,weak,norm⟩,iE,_,_⟩:=joint_wall_graph_time_data W sp wide j left width 0 0 0 0
  have eq (r : ℝ) (hr : r∈Icc (0:ℝ) T.val) : ‖U r‖^2=E r := by
    rw [norm]
    simp only [E,q,actualAncestorReverseWeight,jointAncestorDaviesPotential,zero_mul,add_zero]
    rw [congrArg Subtype.val (projIcc_of_mem T.property hr)]
  let F:=fun r : TimeInterval T=>innerSL ℝ (U r.val)
  have bounded : ∀ x : CellL2,∃ b : ℝ,∀ r : TimeInterval T, ‖F r x‖≤b := by
    intro x
    obtain ⟨b,hb⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=T.val)).exists_bound_of_continuousOn (weak x).continuousOn
    exact ⟨b,fun r=>hb r.val r.property⟩
  obtain ⟨b,hb⟩:=banach_steinhaus (g:=F) bounded
  have ub (r : TimeInterval T) : ‖U r.val‖≤b := by simpa only [F,innerSL_apply_norm] using hb r
  let μ:=(volume:Measure ℝ).restrict (Ioc (0:ℝ) T.val)
  have ae : ∀ᵐ r ∂μ,r∈Ioc (0:ℝ) T.val := ae_restrict_mem measurableSet_Ioc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.property] at ir iE ⊢
  have trueE : Integrable E μ := by
    apply iE.congr
    filter_upwards [ae] with r hr
    exact (norm r).symm.trans (eq r (mem_Icc_of_Ioc hr))
  apply (ir.norm.mul_const (b^2)).mono' (ir.aestronglyMeasurable.mul trueE.aestronglyMeasurable)
  filter_upwards [ae] with r hr
  have rr:=mem_Icc_of_Ioc hr
  have bnd:=ub ⟨r,rr⟩
  change ‖rate r*E r‖≤‖rate r‖*b^2
  rw [norm_mul,←eq r rr,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bnd _) (norm_nonneg _)
end KS.Stability