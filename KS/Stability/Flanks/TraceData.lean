import KS.Stability.Reverse.JointFlankSpatialFamily
import KS.Stability.JointWalls.GraphInitialMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The measured physical flank gauge is jointly continuous along the
whole compact reverse chart, including both true endpoint walls. -/
theorem macro_flank_chart_continuous {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (R : ℝ) (rp : 0<R) (K : ℝ) (kp : 0<K) {T : ℝ≥0} (s l d v e : ℝ) (sp : 0<s) :
    let X:=ancestorReverseChart s T.val l d v e
    let W:=physicalTwoFlankWeight φ hφ R rp K (31/25) (5/4)
    Continuous (fun z : TimeInterval T × Icc (0:ℝ) 1=>W (X (z.1.val,z.2.val)).1 (X (z.1.val,z.2.val)).2) := by
  intro X W
  let Z:=fun z : TimeInterval T × Icc (0:ℝ) 1=>X (z.1.val,z.2.val)
  have zc : Continuous Z:=by dsimp only [Z,X,ancestorReverseChart];fun_prop
  apply continuous_iff_continuousAt.mpr
  intro z
  let t:=(Z z).1
  let x:=(Z z).2
  have tp : 0<t:=by
    change 0<s+T.val-z.1.val
    rw [add_sub_assoc];exact add_pos_of_pos_of_nonneg sp (sub_nonneg.mpr z.1.property.2)
  have tj:=reverse_joint_flank_weight_jet φ hφ R rp kp (31/25) (5/4) (a:=t/2) (b:=t+1) (c:=x-1) (d:=x+1)
    (by linarith only [tp]) (by linarith only [tp]) (by linarith)
  have hood : Icc (t/2) (t+1) ×ˢ Icc (x-1) (x+1) ∈ 𝓝 (Z z) :=
    prod_mem_nhds (Icc_mem_nhds (by change t/2<t;linarith) (by change t<t+1;linarith))
      (Icc_mem_nhds (by change x-1<x;linarith) (by change x<x+1;linarith))
  have atz:=tj.c.continuousAt hood
  exact atz.comp zc.continuousAt

/-- Weak endpoint path and strong initial energy for the same actual
weighted curvature. No additional regularity of the terminal vector is needed. -/
theorem macro_flank_trace_data {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {M : ℝ} {f : CellL2} (l d v e : ℝ)
    (W : ReverseClampedEvolution φ hφ s (affineWall T l v) (affineWall T d e) v e M f)
    (sp : 0<s) (width : ∀ t : TimeInterval T,0<affineWall T d e t)
    {n : ℕ} (j : Fin n→PhysicalFiniteHeightLayer φ hφ) (R : ℝ) (rp : 0<R) (K : ℝ) (kp : 0<K) :
    let θ:=projIcc 0 T.val T.property
    let X:=ancestorReverseChart s T.val l d v e
    let w:=physicalTwoFlankWeight φ hφ R rp K (31/25) (5/4)
    let q:=fun z=>actualAncestorReverseWeight j s T.val l d v e z/w (X z).1 (X z).2
    let P:=fun t=>W.agePath (θ t)
    let E:=fun t=>roughCellPair (fun y=>q ((θ t).val,y)) (P t) (P t)
    ∃ U : ℝ→CellL2,(∀ x,Continuous (fun t=>inner ℝ (U t) x)) ∧
      (∀ t,‖U t‖^2=E t) ∧ ContinuousAt E 0 := by
  intro θ X w q P E
  let B:=actualAncestorReversePotential j s T.val l d v e
  have xc : Continuous X:=by unfold X ancestorReverseChart;fun_prop
  have Fc : Continuous (fun z : ℝ×ℝ=>∑ i,(j i).observe 0 0 z.2 z.1):=continuous_finsetSum _ (fun i _=>(j i).observe_joint_continuous 0 0)
  have bc : Continuous B:=Fc.comp xc
  have pos (z : ℝ×ℝ) : 0<w (X z).1 (X z).2 := by
    obtain ⟨pos,lo,_⟩:=physicalTwoFlankWeight_bounds φ hφ R rp K (r₀:=31/25) (r₁:=5/4)
      (by norm_num) (by norm_num) (by norm_num) (X z).1 (X z).2
    exact pos.trans_le lo
  let half : C(TimeInterval T × Icc (0:ℝ) 1,ℝ) := ⟨fun z=>Real.exp (B (z.1.val,z.2.val))/
    Real.sqrt (w (X (z.1.val,z.2.val)).1 (X (z.1.val,z.2.val)).2),
    (Real.continuous_exp.comp (bc.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))).div
      (Real.continuous_sqrt.comp (macro_flank_chart_continuous R rp K kp s l d v e sp))
      (fun z=>(Real.sqrt_pos.mpr (pos (z.1.val,z.2.val))).ne')⟩
  let U:=fun t=>cellMultiplication (half.curry (θ t)) (P t)
  have eqn (t : ℝ) : ‖U t‖^2=E t := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae (μ:=cellMeasure)
    filter_upwards [cell_product_ae (half.curry (θ t)) (P t),ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y A hy
    change (U t) y=Real.exp (B ((θ t).val,(clipToInterval y).val))/Real.sqrt (w (X ((θ t).val,(clipToInterval y).val)).1 (X ((θ t).val,(clipToInterval y).val)).2)*P t y at A
    rw [Real.inner_apply,A,show (clipToInterval y).val=y from congrArg Subtype.val (projIcc_of_mem zero_le_one (mem_Icc_of_Ioc hy))]
    let z:=((θ t).val,y)
    change _=Real.exp (2*B z)/w (X z).1 (X z).2*(P t y*P t y)
    rw [two_mul,Real.exp_add]
    have sqrtEq:=Real.sq_sqrt (pos z).le
    have H:=Real.sqrt_pos.mpr (pos z)
    change (Real.exp (B z)/Real.sqrt (w (X z).1 (X z).2)*P t y)*(Real.exp (B z)/Real.sqrt (w (X z).1 (X z).2)*P t y)=_
    rw [←sq (Real.exp (B z)/Real.sqrt (w (X z).1 (X z).2)*P t y),mul_pow,div_pow,sqrtEq]
    ring
  refine ⟨U,reverse_moving_weighted_weak_trace W sp width half.curry,eqn,?_⟩
  have init : θ 0=initialTime T:=projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  have pc : ContinuousAt P 0:= (show ContinuousAt W.agePath (θ 0) from init.symm ▸ W.terminalContinuous).comp
    (continuous_projIcc (h:=T.property)).continuousAt
  have c:=((cellMultiplication.continuous.comp half.curry.continuous).comp (continuous_projIcc (h:=T.property))).continuousAt (x:=(0:ℝ))
  rw [←show (fun r=>‖U r‖^2)=E from funext eqn]
  exact (c.clm_apply pc).norm.pow 2


end KS.Stability
