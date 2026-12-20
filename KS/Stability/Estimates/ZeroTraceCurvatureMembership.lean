import KS.Stability.Estimates.EnergyCurvatureProjection
import KS.Stability.Clamped.CurvatureSlicesTransferExtend
import KS.Stability.Clamped.ResolventInjective

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

local instance : CompleteSpace curvatureSpace :=
  (LinearMap.range cellResolventD2.toLinearMap).isClosed_topologicalClosure.completeSpace_coe

/-- Genuine two-fold weak integration by parts; no endpoint term is omitted. -/
theorem zero_jet_pair {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) (g dg ddg : C(ℝ,ℝ))
    (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : ∀ x, HasDerivAt dg (ddg x) x) :
    inner ℝ p (cellRestrict ddg) = inner ℝ h (cellRestrict g) := by
  rw [H.1 dg ddg hdg,H.2 g dg hg,neg_neg]

theorem zero_jet_pair_smooth {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) :
    inner ℝ p (cellRestrict ⟨iteratedDeriv 2 g,hg.continuous_iteratedDeriv' 2⟩) =
      inner ℝ h (cellRestrict ⟨g,hg.continuous⟩) := by
  exact zero_jet_pair H ⟨g,hg.continuous⟩ ⟨deriv g,hg.continuous_deriv (by decide)⟩
    ⟨iteratedDeriv 2 g,hg.continuous_iteratedDeriv' 2⟩
    (fun x => (hg.differentiable (by decide) x).hasDerivAt)
    (fun x => by
      change HasDerivAt (deriv g) (iteratedDeriv 2 g x) x
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
        (hg.differentiable_deriv_two x).hasDerivAt)

theorem zero_jet_green_pair {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) (q : CellL2) :
    inner ℝ p q = inner ℝ h (cellResolventD2 q) := by
  apply cell_restrict_dense.induction_on
    (p := fun q => inner ℝ p q = inner ℝ h (cellResolventD2 q)) q
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro f
  obtain ⟨hg,_,_,_,_,hg4⟩ := clamped_green_inverse f.continuous
  have hg2 : ContDiff ℝ 2 (iteratedDeriv 2 (cellGreen f)) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (show ContDiff ℝ 2 (deriv (deriv (cellGreen f))) from hg.deriv'.deriv')
  have he : iteratedDeriv 2 (iteratedDeriv 2 (cellGreen f)) = f := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hg4
  have ht := zero_jet_pair_smooth H _ hg2
  have heC : (⟨iteratedDeriv 2 (iteratedDeriv 2 (cellGreen f)),
      hg2.continuous_iteratedDeriv' 2⟩ : C(ℝ,ℝ))=f := by
    ext x
    exact congrFun he x
  rw [heC] at ht
  rw [resolvent_on_continuous]
  change inner ℝ p (cellRestrict f) = inner ℝ h
    (cellRestrict ⟨iteratedDeriv 2 (cellGreen f),_⟩)
  exact ht

theorem zero_jet_zero_value {dp h : CellL2}
    (H : CellZeroTraceJet 0 dp h) : h=0 := by
  apply smooth_tests_separate
  intro v
  obtain ⟨g,hg,_,_,_,_,ha⟩ := v.property
  have he : cellRestrict ⟨g,hg.continuous⟩ = v.val :=
    Lp.ext ((cell_restrict_ae _).trans ha)
  have ht := zero_jet_pair_smooth H g (hg.of_le (by decide))
  rw [he,inner_zero_left] at ht
  simpa only [inner_zero_left] using ht.symm

theorem restrict_zero_trace_derivative (f df : C(ℝ,ℝ))
    (hf : ∀ x, HasDerivAt f (df x) x) (h0 : f 0=0) (h1 : f 1=0) :
    CellZeroTraceDerivative (cellRestrict f) (cellRestrict df) := by
  intro g dg hg
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun x _ => (hf x).mul (hg x))
    (((df.continuous.mul g.continuous).add (f.continuous.mul dg.continuous)).intervalIntegrable ..)
  change (∫ y in (0:ℝ)..1,df y*g y+f y*dg y)=f 1*g 1-f 0*g 0 at H
  rw [intervalIntegral.integral_add (f := fun y => df y*g y) (g := fun y => f y*dg y)
    ((df.continuous.mul g.continuous).intervalIntegrable ..)
    ((f.continuous.mul dg.continuous).intervalIntegrable ..),h0,h1,zero_mul,zero_mul,sub_self] at H
  rw [cell_inner_from_reps (cell_restrict_ae f).symm (cell_restrict_ae dg).symm,
    cell_inner_from_reps (cell_restrict_ae df).symm (cell_restrict_ae g).symm]
  linarith

theorem resolvent_derivative_test (m : ℕ) (hm : m≤1) (q : CellL2)
    (g dg : C(ℝ,ℝ)) (hd : ∀ x, HasDerivAt g (dg x) x) :
    inner ℝ (cellResolventJet m (by omega) q) (cellRestrict dg) =
      -inner ℝ (cellResolventJet (m+1) (by omega) q) (cellRestrict g) := by
  apply cell_restrict_dense.induction_on
    (p := fun q => inner ℝ (cellResolventJet m (by omega) q) (cellRestrict dg) =
      -inner ℝ (cellResolventJet (m+1) (by omega) q) (cellRestrict g)) q
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro f
  obtain ⟨hF,f0,f1,df0,df1,_⟩ := clamped_green_inverse f.continuous
  rw [resolvent_on_continuous,resolvent_on_continuous]
  apply restrict_zero_trace_derivative (greenJetC m (by omega) f)
    (greenJetC (m+1) (by omega) f) ?_ ?_ ?_ g dg hd
  · intro x
    change HasDerivAt (iteratedDeriv m (cellGreen f))
      (iteratedDeriv (m+1) (cellGreen f) x) x
    simpa only [iteratedDeriv_succ] using
      (hF.differentiable_iteratedDeriv m (by exact_mod_cast (show m<4 by omega)) x).hasDerivAt
  · interval_cases m <;> simpa only [greenJetC,ContinuousMap.coe_mk,
      iteratedDeriv_zero,iteratedDeriv_one] using (by assumption)
  · interval_cases m <;> simpa only [greenJetC,ContinuousMap.coe_mk,
      iteratedDeriv_zero,iteratedDeriv_one] using (by assumption)

theorem resolvent_zero_trace_jet (q : CellL2) :
    CellZeroTraceJet (cellResolvent q) (cellResolventD q)
      (cellResolventD2 q) :=
  ⟨resolvent_derivative_test 0 (by decide) q,
   resolvent_derivative_test 1 (by decide) q⟩

/-- Closing the range keeps both weak derivatives and all four endpoint traces. -/
theorem curvature_space_zero_trace_jet {z : CellL2}
    (hz : z ∈ curvatureSpace) :
    CellZeroTraceJet (cellVolterra (cellVolterra z)) (cellVolterra z) z := by
  change z ∈ closure (range fun q => cellResolventD2 q) at hz
  constructor
  · intro g dg hd
    refine closure_minimal (t := {w : CellL2 |
      inner ℝ (cellVolterra (cellVolterra w)) (cellRestrict dg) =
        -inner ℝ (cellVolterra w) (cellRestrict g)})
      ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hz
    rintro _ ⟨q,rfl⟩
    change inner ℝ (cellVolterra (cellVolterra (cellResolventD2 q)))
      (cellRestrict dg) =
        -inner ℝ (cellVolterra (cellResolventD2 q)) (cellRestrict g)
    rw [volterra_sq_resolventD2,volterra_resolventD2]
    exact (resolvent_zero_trace_jet q).1 g dg hd
  · intro g dg hd
    refine closure_minimal (t := {w : CellL2 |
      inner ℝ (cellVolterra w) (cellRestrict dg) =
        -inner ℝ w (cellRestrict g)})
      ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hz
    rintro _ ⟨q,rfl⟩
    change inner ℝ (cellVolterra (cellResolventD2 q)) (cellRestrict dg) =
      -inner ℝ (cellResolventD2 q) (cellRestrict g)
    rw [volterra_resolventD2]
    exact (resolvent_zero_trace_jet q).2 g dg hd

theorem zero_trace_derivative_sub {p dp q dq : CellL2}
    (hp : CellZeroTraceDerivative p dp) (hq : CellZeroTraceDerivative q dq) :
    CellZeroTraceDerivative (p-q) (dp-dq) := by
  intro g dg hd
  rw [inner_sub_left,inner_sub_left,hp g dg hd,hq g dg hd]
  ring

/-- The projection is the identity on the curvature of EVERY genuine zero-trace
jet. Neither extra smoothness nor a prior curvature-space assumption is used. -/
theorem zero_jet_curvature_projection {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) : curvatureProjection h=h := by
  have hz : curvatureProjection h ∈ curvatureSpace :=
    Submodule.starProjection_apply_mem _ _
  have HZ := curvature_space_zero_trace_jet hz
  have HK : CellZeroTraceJet
      (p-cellVolterra (cellVolterra (curvatureProjection h)))
      (dp-cellVolterra (curvatureProjection h)) (h-curvatureProjection h) :=
    ⟨zero_trace_derivative_sub H.1 HZ.1,
     zero_trace_derivative_sub H.2 HZ.2⟩
  have hp0 : p-cellVolterra (cellVolterra (curvatureProjection h))=0 := by
    apply ext_inner_right ℝ
    intro q
    rw [inner_zero_left,zero_jet_green_pair HK q]
    exact Submodule.starProjection_inner_eq_zero h _ (resolventD2_mem q)
  rw [hp0] at HK
  exact (sub_eq_zero.mp (zero_jet_zero_value HK)).symm

theorem zero_jet_curvature_mem {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) : h ∈ curvatureSpace := by
  rw [← zero_jet_curvature_projection H]
  exact Submodule.starProjection_apply_mem _ _

/-- The usable weak-equation interface: the projection can be removed from
the forcing when the OTHER slot is an actual transferred test curvature. -/
theorem zero_jet_projection_pair {p dp h : CellL2}
    (H : CellZeroTraceJet p dp h) (z : CellL2) :
    inner ℝ (curvatureProjection z) h = inner ℝ z h := by
  change inner ℝ (curvatureSpace.starProjection z) h = inner ℝ z h
  rw [Submodule.inner_starProjection_left_eq_right]
  change inner ℝ z (curvatureProjection h) = inner ℝ z h
  rw [zero_jet_curvature_projection H]

end KS.Stability
