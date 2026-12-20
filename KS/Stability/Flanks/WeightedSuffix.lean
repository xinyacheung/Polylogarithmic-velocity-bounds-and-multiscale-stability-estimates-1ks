import KS.Stability.JointWalls.SingleTerminalReceiver
import KS.Stability.PhysicalSpace.TwoFlankWeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The measured squared norm at an endpoint, after applying the
ancestor conjugation, uses the reciprocal of the physical flank weight. -/
noncomputable def macroFlankMass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : 0<r) (K t l d : ℝ) (p : CellL2) : ℝ :=
  ∫ x,(p x)^2 / physicalTwoFlankWeight φ hφ r hr K (31/25) (5/4) t (l+d*x) ∂cellMeasure

theorem macro_flank_mass_bounds (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : 0<r) (K t l d : ℝ) (kp : 0<K) (tp : 0<t) (p : CellL2) :
    ‖p‖^2≤macroFlankMass φ hφ r hr K t l d p ∧ macroFlankMass φ hφ r hr K t l d p≤2*‖p‖^2 := by
  let w:=fun x : ℝ=>physicalTwoFlankWeight φ hφ r hr K (31/25) (5/4) t (l+d*x)
  have bounds (x : ℝ) : 1/2≤w x ∧ w x≤1 := by
    obtain ⟨_,lo,hi⟩:=physicalTwoFlankWeight_bounds φ hφ r hr K (r₀:=31/25) (r₁:=5/4)
      (by norm_num) (by norm_num) (by norm_num) t (l+d*x)
    exact ⟨(by norm_num : (1:ℝ)/2≤min (1-3*(5/4:ℝ)^4/20) (17/20)).trans lo,hi⟩
  have wc : Continuous w:=(physicalTwoFlankWeight_space_contDiff φ hφ r hr kp (31/25) (5/4) tp).continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have integral := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable p)).mp (Lp.memLp p)
  have cap (x : ℝ) : (p x)^2≤(p x)^2/w x ∧ (p x)^2/w x≤2*(p x)^2 := by
    obtain ⟨lo,hi⟩:=bounds x
    have pos : 0<w x:=by linarith
    refine ⟨(le_div_iff₀ pos).mpr (mul_le_of_le_one_right (sq_nonneg _) hi),(div_le_iff₀ pos).mpr ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg (p x))]
  have dom:=integral.const_mul 2
  have weight : Integrable (fun x=>(p x)^2/w x) cellMeasure := by
    apply dom.mono' (((Lp.aestronglyMeasurable p).pow 2).div₀ wc.aestronglyMeasurable)
    filter_upwards with x
    change ‖(p x)^2/w x‖≤2*(p x)^2
    rw [Real.norm_eq_abs,abs_of_nonneg ((sq_nonneg _).trans (cap x).1)]
    exact (cap x).2
  have mass : (∫ x,(p x)^2 ∂cellMeasure)=‖p‖^2 := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def];simp only [Real.inner_apply,sq]
  refine ⟨mass ▸ integral_mono integral weight (fun x=>(cap x).1),?_⟩
  have upper:=integral_mono weight dom (fun x=>(cap x).2)
  rw [integral_const_mul,mass] at upper
  exact upper

/-- All fine cells use the same physical time-dependent weight. The
endpoint comparison costs a factor of two in squared norm exactly once. -/
theorem macro_flank_weighted_suffix {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {a : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ A a d α)
    (G : JointWallPhysicalReceiverGrid w) (r : ℝ) (hr : 0<r) (K : ℝ) (kp : 0<K)
    (g : CellL2) (fee : Fin G.n→ℝ) (U : ℝ) (total : ∑ i,fee i≤U) :
    let E:=fun i=>macroFlankMass φ hφ r hr K (G.t i) (w.L (G.t i)) (w.D (G.t i)) (G.suffix i g)
    (∀ i : Fin G.n,E i.castSucc≤Real.exp (fee i)*E i.succ) →
    ‖ContinuousLinearMap.adjoint G.flow g‖^2≤2*Real.exp U*‖g‖^2 := by
  intro E step
  let e:=Fin.last G.n
  have bound (i) := macro_flank_mass_bounds φ hφ r hr K (G.t i) (w.L (G.t i)) (w.D (G.t i))
    kp (w.start.trans_le (G.first.symm.trans_le (G.ord (Fin.zero_le i)))) (G.suffix i g)
  have chain (i : Fin (G.n+1)) : E 0≤Real.exp (Fin.partialSum fee i)*E i := by
    induction i using Fin.induction with
    | zero=>simp
    | succ i ih=>
      have H:=ih.trans (mul_le_mul_of_nonneg_left (step i) (Real.exp_pos _).le)
      rw [Fin.partialSum_succ,Real.exp_add,mul_assoc]
      exact H
  have full : Fin.partialSum fee e=∑ i,fee i:=by
    simp only [e,Fin.partialSum,Fin.val_last]
    rw [List.take_of_length_le (by simp),Fin.sum_ofFn]
  have first : ContinuousLinearMap.adjoint G.flow g=G.suffix 0 g := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    let B:=fun i=>ancestorPhysical (jointWallPhysicalAncestor (fun k=>(w.history k).layer) (G.t i))
      (w.L (G.t i)) (w.D (G.t i))
    let J:=fun i : Fin G.n=>jointWallConjugatedFlow (B i.castSucc) (B i.succ) (G.U i).S
    have H:=joint_wall_canonical_conservation J x g e
    have walk:=joint_wall_conjugated_nodes (fun i=>(G.U i).S) B e x
    change wallForwardNodes J e x=_ at walk
    rw [walk] at H
    simpa only [J,B,JointWallPhysicalReceiverGrid.flow,JointWallPhysicalReceiverGrid.suffix,e,
      G.first,G.last,wallReverseNodes,Fin.reverseInduction_last,ContinuousLinearMap.id_apply] using H
  have term : G.suffix e g=g:=by simp [JointWallPhysicalReceiverGrid.suffix,e,wallReverseNodes]
  have L:= (bound 0).1
  have R:= (bound e).2
  change E e≤2*‖G.suffix e g‖^2 at R
  rw [term] at R
  rw [first]
  have H:=chain e
  rw [full] at H
  exact (L.trans H).trans ((mul_le_mul (Real.exp_le_exp.mpr total) R
    ((sq_nonneg _).trans (bound e).1) (Real.exp_pos _).le).trans_eq (by ring))


end KS.Stability

