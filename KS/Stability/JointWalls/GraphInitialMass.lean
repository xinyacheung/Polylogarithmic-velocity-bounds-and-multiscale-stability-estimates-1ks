import KS.Stability.JointWalls.GraphIntegrable
import KS.Stability.Clamped.ReverseMovingGraphData
import KS.Stability.JointWalls.TiltedAncestorTest
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_graph_initial_mass
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (_hs : 0<s) (_hd : ∀ t,0<d t)
    {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width o obs tilt _k : ℝ) :
    let θ := projIcc 0 T.val T.property
    let B := jointAncestorDaviesPotential j s T.val left width v e o obs tilt
    let q := fun r y => Real.exp (2*B ((θ r).val,y))
    let P := fun r => W.agePath (θ r)
    let _w := fun r => d (timeReverse T (θ r))
    let E := fun r => roughCellPair (q r) (P r) (P r)
    ContinuousAt E 0 := by
  intro θ B q P w E
  let X := ancestorReverseChart s T.val left width v e
  have xc : Continuous X := by unfold X ancestorReverseChart;fun_prop
  have Fc : Continuous (fun z : ℝ × ℝ => ∑ i,(j i).observe 0 0 z.2 z.1) :=
    continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous 0 0)
  have bc : Continuous B := (Fc.comp xc).add (continuous_const.mul
    ((continuous_snd.comp xc).sub (continuous_const.add (continuous_const.mul (continuous_fst.comp xc)))))
  let half : C(TimeInterval T × Icc (0:ℝ) 1,ℝ) := ⟨fun z => Real.exp (B (z.1.val,z.2.val)),
    Real.continuous_exp.comp (bc.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  let U := fun r => cellMultiplication (half.curry (θ r)) (P r)
  have eq (r : ℝ) : ‖U r‖^2=E r := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply MeasureTheory.integral_congr_ae (μ:=cellMeasure)
    filter_upwards [cell_product_ae (half.curry (θ r)) (P r),ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y A hy
    have clip := congrArg Subtype.val (projIcc_of_mem zero_le_one (mem_Icc_of_Ioc hy))
    change (U r) y=Real.exp (B ((θ r).val,(clipToInterval y).val))*P r y at A
    change inner ℝ ((U r) y) ((U r) y)=Real.exp (2*B ((θ r).val,y))*(P r y*P r y)
    rw [Real.inner_apply,A,show (clipToInterval y).val=y from clip,two_mul,Real.exp_add]
    ring
  have init : θ 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  have pcont : ContinuousAt P 0 := by
    have H : ContinuousAt W.agePath (θ 0) := init.symm ▸ W.terminalContinuous
    exact H.comp (continuous_projIcc (h:=T.property)).continuousAt
  have c := ((cellMultiplication.continuous.comp half.curry.continuous).comp (continuous_projIcc (h:=T.property))).continuousAt (x:=(0:ℝ))
  have uc : ContinuousAt U 0 := c.clm_apply pcont
  have e : (fun r => ‖U r‖^2)=E := funext eq
  rw [←e]
  exact uc.norm.pow 2
end KS.Stability
