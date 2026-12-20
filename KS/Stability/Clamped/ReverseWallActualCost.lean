import KS.Stability.Clamped.ReverseWallCostLimit

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

noncomputable def wallTimeCoeffs {T : ℝ≥0} (f : C(ℝ,ℝ)) : C(TimeInterval T,ℝ) :=
  ⟨fun t => f t.val,f.continuous.comp continuous_subtype_val⟩

/-- Actual source-19 wall cost for the original forward CHILD trajectory and
physical reverse MOTHER trajectory, on their same chronological slab. The
operator uses exactly their wall coordinates. The cutoff is fixed in child
reference coordinates and the shifted mother time stays in the true slab. -/
theorem forward_reverse_fixed_cut_wall_cost_limit
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec MU MQ : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec MU f)
    (V : ReverseClampedEvolution φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em MQ g)
    (A B a b : ℝ) (h0A : 0≤A) (hAa : A<a) (hab : a≤b) (hbB : b<B) (hBT : B≤T.val)
    (hpos : ∀ t ∈ Icc A B,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc A B,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo A B,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    let θ := projIcc 0 T.val T.property
    let U := fun r => W.path (θ r)
    let dU := fun r => cellVolterra (W.curvature r)
    let Z := fun r => W.curvature r
    let Q := fun r => V.physicalPath (θ r)
    Tendsto (fun h : ℝ => h⁻¹*(∫ r in a..b,inner ℝ
      ((fixedCutWallOperator lm lc dm dc q (r+h)-
        fixedCutWallOperator lm lc dm dc q r) (U r)) (Q (r+h)))) (𝓝[>] 0)
      (𝓝 (∫ r in a..b,inner ℝ
        (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z r) (Q r))) := by
  intro θ U dU Z Q
  obtain ⟨hU,hdU,hZ,hjet⟩ := actual_forward_wall_jet_inputs W a b
    (h0A.trans hAa.le) (hbB.le.trans hBT)
  obtain ⟨hQ,hK⟩ := actual_reverse_wall_cost_inputs V
  have H := fixed_cut_actual_wall_cost_limit lm lc dm dc vm vc em ec A B a b
    hAa hab hbB hpos hsub hw q dq ddq hq hdq U dU Z Q hU hdU hZ hjet
      (Real.sqrt (Real.exp (max (1+MQ) 0*T.val)*‖g‖^2)) hK hQ
  exact H

/-- The operator in the cost theorem is the pre-existing physical transfer
T₀ composed with the fixed child cutoff, not a surrogate profile operator. -/
theorem fixed_cut_wall_eq_original_transfer (lm lc dm dc : C(ℝ,ℝ))
    (q : C(ℝ,ℝ)) (r : ℝ) :
    fixedCutWallOperator lm lc dm dc q r =
      wallTransfer (lc r) (dc r) (lm r) (dm r)
        ⟨fun y => q y.val,q.continuous.comp continuous_subtype_val⟩ := by
  ext z
  rfl

end KS.Stability

