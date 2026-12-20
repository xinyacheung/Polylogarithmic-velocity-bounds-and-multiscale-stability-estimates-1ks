import KS.Stability.Clamped.ReverseWallFullDensity

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The actual source-19 wall density is integrable up to BOTH original time
endpoints. This includes T=0, for which the time domain is empty. -/
theorem forward_reverse_wall_density_integrable
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec MU MQ : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec MU f)
    (V : ReverseClampedEvolution φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em MQ g)
    (hpos : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo 0 T.val,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    let θ := projIcc 0 T.val T.property
    let U := fun r => W.path (θ r)
    let dU := fun r => cellVolterra (W.curvature r)
    let Z := fun r => W.curvature r
    let Q := fun r => V.physicalPath (θ r)
    IntegrableOn (fun r => inner ℝ
      (fixedCutWallForce lm lc dm dc vm vc em ec q dq ddq U dU Z r) (Q r)) (Ioc 0 T.val) := by
  intro θ U dU Z Q
  obtain ⟨hU,hdU,hZ,hjet⟩ := actual_forward_wall_jet_inputs W 0 T.val le_rfl le_rfl
  obtain ⟨hQ,hK⟩ := actual_reverse_wall_cost_inputs V
  have H := fixed_cut_wall_density_integrable lm lc dm dc vm vc em ec T.val T.property
    hpos hsub hw q dq ddq hq hdq U dU Z Q hU hdU hZ hjet
    (Real.sqrt (Real.exp (max (1+MQ) 0*T.val)*‖g‖^2)) hK hQ
  exact H

end KS.Stability
