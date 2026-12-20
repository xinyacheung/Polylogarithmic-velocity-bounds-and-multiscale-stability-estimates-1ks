import KS.Stability.Clamped.ForwardAncestorAffineCollar
import KS.Stability.Clamped.ForwardGraphIntegrable
import KS.Stability.Estimates.MovingWeightedGraphData
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem actual_forward_ancestor_graph_time_data
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width k : ℝ) :
    let θ := projIcc 0 T.val T.property
    let B := fun z => -actualAncestorForwardPotential j s left width v e z
    let q := fun r y => Real.exp (2*B ((θ r).val,y))
    let P := fun r => W.path (θ r)
    let w := fun r => d (θ r)
    let E := fun r => roughCellPair (q r) (P r) (P r)
    let D := fun r => (k^4*E r+(w r)⁻¹^2*roughCellPair (q r) (cellVolterra (W.curvature r)) (cellVolterra (W.curvature r))+
        (w r)⁻¹^4*roughCellPair (q r) (W.curvature r) (W.curvature r))/16
    (∃ U : ℝ → CellL2,(∀ z,Continuous (fun r => inner ℝ (U r) z)) ∧ ∀ r,‖U r‖^2=E r) ∧
      IntervalIntegrable E volume 0 T.val ∧ IntervalIntegrable D volume 0 T.val ∧ (∀ r,0≤D r) ∧ ContinuousAt E 0 := by
  intro θ B q P w E D
  let X := ancestorForwardChart s left width v e
  have xc : Continuous X := by unfold X ancestorForwardChart;fun_prop
  have Fc : Continuous (fun z : ℝ × ℝ => ∑ i,(j i).observe 0 0 z.2 z.1) :=
    continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous 0 0)
  have bc : Continuous B := by
    change Continuous (fun z => -(∑ i,(j i).observe 0 0 (X z).2 (X z).1))
    exact (Fc.comp xc).neg
  let half : C(TimeInterval T × Icc (0:ℝ) 1,ℝ) := ⟨fun z => Real.exp (B (z.1.val,z.2.val)),
    Real.continuous_exp.comp (bc.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  let U := fun r => cellMultiplication (half.curry (θ r)) (P r)
  have eq (r : ℝ) : ‖U r‖^2=E r := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae (μ:=cellMeasure)
    filter_upwards [cell_product_ae (half.curry (θ r)) (P r),ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y A hy
    have clip := congrArg Subtype.val (projIcc_of_mem zero_le_one (mem_Icc_of_Ioc hy))
    change (U r) y=Real.exp (B ((θ r).val,(clipToInterval y).val))*P r y at A
    change inner ℝ ((U r) y) ((U r) y)=Real.exp (2*B ((θ r).val,y))*(P r y*P r y)
    rw [Real.inner_apply,A,show (clipToInterval y).val=y from clip,two_mul,Real.exp_add]
    ring
  refine ⟨⟨U,moving_weighted_weak_trace W hs hd half.curry,eq⟩,?_⟩
  let c := fun z : TimeInterval T × ℝ => Real.exp (2*B (z.1.val,z.2))
  have cc : Continuous c := Real.continuous_exp.comp (continuous_const.mul (bc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have iE := actual_forward_graph_integrable c cc P (actual_clamped_path_memLp W)
  have i₂ := actual_forward_graph_integrable c cc _ (Lp.memLp W.curvature)
  have i₁ := actual_forward_graph_integrable c cc _ (time_volterra_memLp _ (Lp.memLp W.curvature))
  let inv : C(TimeInterval T,ℝ) := ⟨fun t => (d t)⁻¹,
    d.continuous.inv₀ (fun t => (hd t).ne')⟩
  have mult (a : ℕ) (H : ℝ → ℝ) (I : Integrable H (timeMeasure T)) :
      Integrable (fun r => (w r)⁻¹^a*H r) (timeMeasure T) :=
    I.bdd_mul (((inv^a).continuous.comp (continuous_projIcc (h:=T.property))).aestronglyMeasurable)
      (Eventually.of_forall (fun r => (inv^a).norm_coe_le_norm (θ r)))
  have intD : Integrable D (timeMeasure T) := (((iE.const_mul (k^4)).add (mult 2 _ i₁)).add (mult 4 _ i₂)).div_const 16
  have pos (r : ℝ) (x : CellL2) : 0≤roughCellPair (q r) x x :=
    integral_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr iE,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr intD,?_,?_⟩
  · intro r
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (pos r _))
      (mul_nonneg (sq_nonneg _) (pos r _))) (mul_nonneg (by positivity) (pos r _))) (by norm_num)
  · have init : θ 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
    have hc : ContinuousAt P 0 := by
      have H : ContinuousAt W.path (θ 0) := init.symm ▸ W.initialContinuous
      exact H.comp (continuous_projIcc (h:=T.property)).continuousAt
    have H := ((cellMultiplication.continuous.comp half.curry.continuous).comp
      (continuous_projIcc (h:=T.property))).continuousAt (x:=(0:ℝ))
    have ht : ContinuousAt U 0 := H.clm_apply hc
    rw [←funext eq]
    exact ht.norm.pow 2
end KS.Stability