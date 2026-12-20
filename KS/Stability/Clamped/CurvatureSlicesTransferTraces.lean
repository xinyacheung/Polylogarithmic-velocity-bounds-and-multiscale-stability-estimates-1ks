import KS.Stability.Clamped.CurvatureSlicesTransfer

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Unrestricted spatial tests encode BOTH zero boundary traces. In particular,
this is stronger than testing only in the open cell, and is the first-order
weak identity required by zero extension to any larger interval. -/
def CellZeroTraceDerivative (p dp : CellL2) : Prop :=
  ∀ g dg : C(ℝ,ℝ), (∀ x, HasDerivAt g (dg x) x) →
    inner ℝ p (cellRestrict dg) = -inner ℝ dp (cellRestrict g)

/-- A weak H² jet with value and first-derivative zero traces at both ends.
No pointwise values of an arbitrary L² representative are asserted. -/
def CellZeroTraceJet (p dp ddp : CellL2) : Prop :=
  CellZeroTraceDerivative p dp ∧ CellZeroTraceDerivative dp ddp

noncomputable def cellOneC : C(ℝ,ℝ) := ⟨fun _ => 1,continuous_const⟩

theorem right_primitive_of_derivative (g dg : C(ℝ,ℝ))
    (hd : ∀ x, HasDerivAt g (dg x) x) :
    cellRightPrimitiveC dg = g 1 • cellOneC-g := by
  have H (x : ℝ) : primitiveC dg x=g x-g 0 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := x) (fun y _ => hd y) (dg.continuous.intervalIntegrable ..)
  ext x
  change primitiveC dg 1-primitiveC dg x=g 1*1-g x
  rw [H,H]
  ring

/-- General Volterra integration by parts. Its right trace is the mass of z;
its left trace is zero. -/
theorem volterra_weak_derivative (z : CellL2) (g dg : C(ℝ,ℝ))
    (hd : ∀ x, HasDerivAt g (dg x) x) :
    inner ℝ (cellVolterra z) (cellRestrict dg)=
      g 1*inner ℝ z (cellRestrict cellOneC)-inner ℝ z (cellRestrict g) := by
  rw [volterra_duality,right_primitive_of_derivative g dg hd,
    map_sub,map_smul,inner_sub_right,inner_smul_right]

theorem volterra_zero_trace (z : CellL2)
    (hm : inner ℝ z (cellRestrict cellOneC)=0) :
    CellZeroTraceDerivative (cellVolterra z) z := by
  intro g dg hd
  simpa only [hm,mul_zero,zero_sub] using volterra_weak_derivative z g dg hd

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- The two masses vanish on the same curvature slices. This is precisely
the two-moment endpoint condition, in the L² pairing needed by Volterra. -/
theorem clamped_curvature_volterra_masses
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T,
      inner ℝ (W.curvature r) (cellRestrict cellOneC)=0 ∧
      inner ℝ (cellVolterra (W.curvature r)) (cellRestrict cellOneC)=0 := by
  let a : C(ℝ,ℝ) := ⟨fun x => 1-x,continuous_const.sub continuous_id⟩
  have Hright : cellRightPrimitiveC cellOneC=a := by
    ext x
    change (∫ y in (0:ℝ)..1,(1:ℝ))-(∫ y in (0:ℝ)..x,(1:ℝ))=1-x
    simp
  have h0 : ((0:CellL2) : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (cellOneC : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 cellMeasure] with x hx
    simpa [cellOneC,iteratedDeriv_const] using hx
  have h1 : ((0:CellL2) : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (a : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 cellMeasure] with x hx
    simpa [a,iteratedDeriv_succ,iteratedDeriv_zero] using hx
  filter_upwards [clamped_curvature_slices_uniform_test W] with r hr
  have hmass := hr cellOneC contDiff_const _ 0 (cell_restrict_ae _) h0
  have hmoment := hr a (contDiff_const.sub contDiff_id) _ 0 (cell_restrict_ae _) h1
  rw [inner_zero_right] at hmass hmoment
  refine ⟨hmass,?_⟩
  rw [volterra_duality,Hright]
  exact hmoment

/-- The actual weak evolution has a genuine first weak derivative J₁(curv),
and both p and p' have zero traces at 0 and 1. This consumes the same W,
not an auxiliary replacement path. -/
theorem clamped_curvature_zero_trace_jet
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T,
      CellZeroTraceJet (W.path (projIcc 0 T.val T.property r))
        (cellVolterra (W.curvature r)) (W.curvature r) := by
  filter_upwards [clamped_curvature_double_volterra W,
    clamped_curvature_volterra_masses W] with r hr hm
  rw [← hr]
  exact ⟨volterra_zero_trace _ hm.2,volterra_zero_trace _ hm.1⟩

/-- The zero-extension derivative identities, expressed without choosing
point values at the endpoints. Every C¹ whole-line test is allowed. -/
theorem zero_trace_derivative_integral {p dp : CellL2}
    (h : CellZeroTraceDerivative p dp) (g dg : C(ℝ,ℝ))
    (hd : ∀ x, HasDerivAt g (dg x) x) :
    (∫ x in (0:ℝ)..1,p x*dg x)=-(∫ x in (0:ℝ)..1,dp x*g x) := by
  simpa only [cell_inner_from_reps (x := p) EventuallyEq.rfl
      (cell_restrict_ae dg).symm,
    cell_inner_from_reps (x := dp) EventuallyEq.rfl
      (cell_restrict_ae g).symm] using h g dg hd

end KS.Stability
