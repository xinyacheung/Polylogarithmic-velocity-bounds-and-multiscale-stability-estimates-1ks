import KS.Stability.Estimates.PositiveMildThirdDerivativeLift
import KS.Stability.PhysicalSpace.ActualHigherStaggeredRestart
open Set MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ContDiff Topology
namespace KS.Stability

noncomputable def jetProject {α : Type*} [TopologicalSpace α]
    (p : H2 →L[ℂ] L2) (G : C(α,H2)) : C(α,L2) :=
  ⟨fun s => p (G s),p.continuous.comp G.continuous⟩

/-- An H² restart on each subinterval of this same positive-time chart. -/
def jetRestarts {a T : ℝ≥0} (X G : C(Icc (a:ℝ) (T:ℝ),H2)) : Prop :=
  ∀ (b : ℝ≥0) (ab : a≤b) (bt : b≤T),
    let i := includeH2TailInterval a b T ab
    ∀ t, X (i t)=evolutionH2 0 (h2TailElapsed t) (X (i (h2TailStartTime bt))) -
      h2TailIntegral 0 bt (jetProject h2ToL2 (G.comp i)) t

private theorem commutes {a T : ℝ≥0} (at' : a≤T) (G : C(Icc (a:ℝ) (T:ℝ),H2))
    (t : Icc (a:ℝ) (T:ℝ)) :
    h2D1 (h2TailIntegral 0 at' (jetProject h2ToL2 G) t)=
      h2ToL2 (h2TailIntegral 0 at' (jetProject h2D1 G) t) := by
  rw [h2D1_h2TailIntegral,h2ToL2_h2TailIntegral]
  apply intervalIntegral.integral_congr
  intro s _
  by_cases hs : s<(t:ℝ)
  · rw [tailDerivativeIntegrand,dite_eq_left hs,tailDerivativeIntegrand,dite_eq_left hs]
    congr 1
    apply l2_toDistribution_injective
    change (evolutionD2 0 _ _ (h2ToL2 _) : 𝓢'(ℝ,ℂ))=(evolutionD1 0 _ _ (h2D1 _) : 𝓢'(ℝ,ℂ))
    rw [←distribution_derivative_evolutionD1,evolutionD1_h2ToL2,distribution_derivative_evolution]
  · simp [tailDerivativeIntegrand,hs]

/-- Delay away from the initial point of the chart to obtain one additional
H² lift of the same weak derivative. The source remains the actual G. -/
theorem reverse_joint_delayed_jet_lift {a d T : ℝ≥0} (ad : a<d) (dt : d≤T)
    (X G : C(Icc (a:ℝ) (T:ℝ),H2)) (restart : jetRestarts X G) :
    ∃ Z : C(Icc (d:ℝ) (T:ℝ),H2), ∀ s,
      h2ToL2 (Z s)=h2D1 (X (includeH2TailInterval a d T ad.le s)) := by
  let at' := ad.le.trans dt
  let i := includeH2TailInterval a d T ad.le
  let E := linearH2TailLift 0 a d T ad dt (h2D1 (X (h2TailStartTime at')))
  refine ⟨E-(h2TailIntegral 0 at' (jetProject h2D1 G)).comp i,?_⟩
  intro s
  have P := restart a le_rfl at' (i s)
  change X (i s)=evolutionH2 0 _ (X (h2TailStartTime at'))-h2TailIntegral 0 at' (jetProject h2ToL2 G) (i s) at P
  change h2ToL2 (E s-h2TailIntegral 0 at' (jetProject h2D1 G) (i s))=h2D1 (X (i s))
  rw [P,map_sub,map_sub,h2D1_evolutionH2,commutes]
  dsimp only [E]
  rw [linearH2TailLift_apply,h2ToL2_evolutionL2ToH2]

/-- Once both derivatives have H² lifts, every positive restart of X is
inherited by its derivative with the differentiated source. -/
theorem reverse_joint_inherit_jet_restart {a d T : ℝ≥0} (ad : a≤d)
    (X G : C(Icc (a:ℝ) (T:ℝ),H2)) (Z W : C(Icc (d:ℝ) (T:ℝ),H2))
    (restart : jetRestarts X G)
    (xz : ∀ s,h2ToL2 (Z s)=h2D1 (X (includeH2TailInterval a d T ad s)))
    (gw : ∀ s,h2ToL2 (W s)=h2D1 (G (includeH2TailInterval a d T ad s))) :
    jetRestarts Z W := by
  intro b db bt i t
  let j := includeH2TailInterval a b T (ad.trans db)
  have old := restart b (ad.trans db) bt t
  change X (j t)=evolutionH2 0 _ (X (j (h2TailStartTime bt)))-_ at old
  have pg : jetProject h2D1 (G.comp j)=jetProject h2ToL2 (W.comp i) :=
    ContinuousMap.ext fun s => (gw (i s)).symm
  apply h2ToL2_injective
  rw [map_sub,h2ToL2_evolutionH2,xz,xz]
  change h2D1 (X (j t))=_
  rw [old,map_sub,h2D1_evolutionH2,commutes,pg]
  rfl

end KS.Stability

