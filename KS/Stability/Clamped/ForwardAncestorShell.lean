import KS.Stability.Clamped.ForwardAncestorClosed
import KS.Stability.Clamped.ForwardPhysicalRawNorms
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

private theorem continuous_actual_forward_ancestor_potential
    {n : ℕ} {φ : H1} {hφ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (s left width v e : ℝ) :
    Continuous (actualAncestorForwardPotential j s left width v e) := by
  let X := ancestorForwardChart s left width v e
  have xc : Continuous X := by unfold X ancestorForwardChart; fun_prop
  have Fc : Continuous (fun z : ℝ × ℝ => ∑ i,(j i).observe 0 0 z.2 z.1) :=
    continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous 0 0)
  exact Fc.comp xc

noncomputable def actualAncestorForwardExponent
    {n : ℕ} {φ : H1} {hφ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (s left width v e r : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => -actualAncestorForwardPotential j s left width v e (r,y),
    (continuous_actual_forward_ancestor_potential j s left width v e).neg.comp
      (continuous_const.prodMk continuous_id)⟩

set_option maxHeartbeats 1000000 in
/-- The actual closed forward window conclusion in the three-norm shell
format. Its remaining premise is precisely the interior signed rate,
with the same fixed ancestor and actual test on both sides. -/
theorem actual_forward_ancestor_shell_of_interior
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width k Γ : ℝ)
    (hΓ : 0≤Γ) (℘ : ℝ) (hk : 1≤k) (h℘ : 192≤℘) :
    let θ := projIcc 0 T.val T.property
    let B := fun z => -actualAncestorForwardPotential j s left width v e z
    let q := fun r y => Real.exp (2*B ((θ r).val,y))
    let P := fun r => W.path (θ r)
    let w := fun r => d (θ r)
    let E := fun r => roughCellPair (q r) (P r) (P r)
    let D := fun r => (k^4*E r+(w r)⁻¹^2*roughCellPair (q r) (cellVolterra (W.curvature r)) (cellVolterra (W.curvature r))+
        (w r)⁻¹^4*roughCellPair (q r) (W.curvature r) (W.curvature r))/16
    (∀ a h,0<a → a<h → h<T.val → ∃ F : ℝ → ℝ, IntervalIntegrable F volume a h ∧
        E h-E a=(∫ r in a..h,F r) ∧
        ∀ᵐ r ∂volume.restrict (Ioc a h),F r+D r≤(Γ*k^4)*E r) →
    let X := fun r =>
      let S := actualAncestorForwardExponent j s left width v e (θ r).val
      childJetNorm (w r) (ancestorExp S (P r))
        (ancestorExp S (cellVolterra (W.curvature r))) (ancestorExp S (W.curvature r))
    MemLp X 2 (timeMeasure T) ∧
    ∀ b∈Icc 0 T.val,E b+(∫ r in 0..b,(X r)^2/℘)≤E 0*Real.exp ((Γ*k^4)*b) := by
  intro θ B q P w E D law X
  have Bc : Continuous B := (continuous_actual_forward_ancestor_potential j s left width v e).neg
  let half : C(TimeInterval T × Icc (0:ℝ) 1,ℝ) := ⟨fun z => Real.exp (B (z.1.val,z.2.val)),
    Real.continuous_exp.comp (Bc.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  let S (r : ℝ) := actualAncestorForwardExponent j s left width v e (θ r).val
  have mul_eq (r : ℝ) (g : CellL2) :
      ancestorExp (S r) g=cellMultiplication (half.curry (θ r)) g := by
    apply Lp.ext
    filter_upwards [cell_mulC_ae (ancestorExpC (S r)) g,
      cell_product_ae (half.curry (θ r)) g,
      ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y A C hy
    have clip : (clipToInterval y).val=y := congrArg Subtype.val (projIcc_of_mem zero_le_one (mem_Icc_of_Ioc hy))
    change (ancestorExp (S r) g) y=Real.exp (B ((θ r).val,y))*g y at A
    change (cellMultiplication (half.curry (θ r)) g) y=
      Real.exp (B ((θ r).val,(clipToInterval y).val))*g y at C
    rw [A,C,clip]
  let d₁ : C(TimeInterval T,ℝ) := ⟨fun r => (d r)⁻¹,d.continuous.inv₀ (fun t => (hd t).ne')⟩
  have qlp (v' : ℝ → CellL2) (hv : MemLp v' 2 (timeMeasure T)) :
      MemLp (fun r => ‖ancestorExp (S r) (v' r)‖) 2 (timeMeasure T) := by
    simpa only [mul_eq] using (time_multiplier_memLp half.curry v' hv).norm
  have mult (i : ℕ) (g : ℝ → ℝ) (hg : MemLp g 2 (timeMeasure T)) :
      MemLp (fun r => (w r)⁻¹^i*g r) 2 (timeMeasure T) :=
    (memLp_top_of_bound (((d₁^i).continuous.comp (continuous_projIcc (h:=T.property))).aestronglyMeasurable)
      ‖d₁^i‖ (Eventually.of_forall (fun r => (d₁^i).norm_coe_le_norm (θ r)))).fun_mul hg
  have hp := qlp P (actual_clamped_path_memLp W)
  have h₁ := mult 1 _ (qlp _ (time_volterra_memLp _ (Lp.memLp W.curvature)))
  have h₂ := mult 2 _ (qlp _ (Lp.memLp W.curvature))
  have xeq : X=fun r => ‖ancestorExp (S r) (P r)‖+
      (w r)⁻¹^1*‖ancestorExp (S r) (cellVolterra (W.curvature r))‖+
      (w r)⁻¹^2*‖ancestorExp (S r) (W.curvature r)‖ := by
    funext r
    change childJetNorm _ (ancestorExp (S r) (P r)) _ _=_
    simp only [childJetNorm,pow_one,div_eq_mul_inv,inv_pow]
    ring
  have xlp : MemLp X 2 (timeMeasure T) := xeq.symm ▸ ((hp.add h₁).add h₂)
  refine ⟨xlp,?_⟩
  have out := actual_forward_ancestor_closed_of_interior W hs hd j left width k Γ hΓ law
  obtain ⟨_,_,id,_,_⟩ := actual_forward_ancestor_graph_time_data W hs hd j left width k
  intro b hb
  refine (add_le_add (le_refl (E b)) ?_).trans (out b hb)
  have sub : Ioc 0 b ⊆ Ioc 0 T.val := Ioc_subset_Ioc_right hb.2
  have ix := (xlp.norm.integrable_sq.mono_measure (Measure.restrict_mono_set (μ:=volume) sub)).div_const ℘
  have iD := ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mp id).mono_set sub
  rw [intervalIntegral.integral_of_le hb.1,intervalIntegral.integral_of_le hb.1]
  have iX : Integrable (fun r => (X r)^2/℘) (volume.restrict (Ioc 0 b)) := by
    simpa only [Real.norm_eq_abs,sq_abs] using ix
  refine integral_mono_ae iX iD (Eventually.of_forall fun r => ?_)
  exact actual_forward_raw_norms_weighted (S r) (P r)
    (cellVolterra (W.curvature r)) (W.curvature r) (w r) k ℘ (hd _) hk h℘

end KS.Stability
