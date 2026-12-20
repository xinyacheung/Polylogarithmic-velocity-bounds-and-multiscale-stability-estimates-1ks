import KS.Stability.JointWalls.WallSpatialEmbedding
import KS.Stability.Clamped.Multiplication
import KS.Stability.Clamped.CurvatureSlicesTransferExtend
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Uncut coordinate transfer. At nested walls it is unitary physical
extension into the mother reference cell. -/
noncomputable def wallCoordinateTransfer (lc dc lm dm : ℝ) :
    CellL2 →L[ℝ] CellL2 :=
  (ContinuousLinearMap.adjoint (wallEmbedding lm dm)).comp (wallEmbedding lc dc)

theorem wall_coordinate_pair (lc dc lm dm : ℝ) (f g : CellL2) :
    inner ℝ (wallCoordinateTransfer lc dc lm dm f) g=
      inner ℝ (wallEmbedding lc dc f) (wallEmbedding lm dm g) := by
  change inner ℝ (ContinuousLinearMap.adjoint (wallEmbedding lm dm) (wallEmbedding lc dc f)) g=_
  exact ContinuousLinearMap.adjoint_inner_left (wallEmbedding lm dm) g (wallEmbedding lc dc f)

theorem wall_coordinate_test (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f : CellL2) (g : C(ℝ,ℝ)) :
    inner ℝ (wallCoordinateTransfer lc dc lm dm f) (cellRestrict g)=
      inner ℝ f (cellRestrict (wallCrossTest lc dc lm dm g)) := by
  rw [wall_coordinate_pair]
  exact wall_embedding_cross_test lc dc lm dm hc hm hsub f g

theorem wall_zero_trace_derivative_smul {p dp : CellL2}
    (h : CellZeroTraceDerivative p dp) (a : ℝ) :
    CellZeroTraceDerivative (a • p) (a • dp) := by
  intro g dg hg
  simp only [real_inner_smul_left,h g dg hg,mul_neg]

/-- Exact first weak derivative under nested physical wall coordinates.
The factor is mother width / child width, not its inverse. -/
theorem wall_coordinate_weak_derivative (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) {p dp : CellL2}
    (h : CellZeroTraceDerivative p dp) :
    CellZeroTraceDerivative (wallCoordinateTransfer lc dc lm dm p)
      ((dm/dc) • wallCoordinateTransfer lc dc lm dm dp) := by
  intro g dg hg
  have H := h (wallCrossTest lc dc lm dm g)
    ((dc/dm) • wallCrossTest lc dc lm dm dg)
    (wall_cross_test_derivative lc dc lm dm g dg hg)
  rw [map_smul,inner_smul_right] at H
  have hab : (dm/dc)*(dc/dm)=1 := by field_simp [hc.ne',hm.ne']
  have HH := congrArg (fun z : ℝ => (dm/dc)*z) H
  rw [← mul_assoc,hab,one_mul] at HH
  rw [real_inner_smul_left,wall_coordinate_test lc dc lm dm hc hm hsub,
    wall_coordinate_test lc dc lm dm hc hm hsub]
  simpa only [mul_neg] using HH

/-- A zero-trace H² jet transfers with the full squared width ratio. This
also handles shared walls: no strict buffer is needed for spatial traces. -/
theorem wall_coordinate_zero_trace_jet (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) {p dp ddp : CellL2}
    (h : CellZeroTraceJet p dp ddp) :
    CellZeroTraceJet (wallCoordinateTransfer lc dc lm dm p)
      ((dm/dc) • wallCoordinateTransfer lc dc lm dm dp)
      ((dm/dc)^2 • wallCoordinateTransfer lc dc lm dm ddp) := by
  refine ⟨wall_coordinate_weak_derivative lc dc lm dm hc hm hsub h.1,?_⟩
  have H := wall_zero_trace_derivative_smul
    (wall_coordinate_weak_derivative lc dc lm dm hc hm hsub h.2) (dm/dc)
  simpa only [smul_smul,pow_two] using H

/-- Child and mother have different unitary coordinates. This is the operator
whose matrix element pairs both paths using the same physical Lebesgue measure. -/
noncomputable def wallTransfer (lc dc lm dm : ℝ) (q : CellCoeffs) : CellL2 →L[ℝ] CellL2 :=
  (ContinuousLinearMap.adjoint (wallEmbedding lm dm)).comp
    ((wallEmbedding lc dc).comp (cellMultiplication q))

theorem wall_transfer_eq_coordinate (lc dc lm dm : ℝ) (q : CellCoeffs) (f : CellL2) :
    wallTransfer lc dc lm dm q f=
      wallCoordinateTransfer lc dc lm dm (cellMultiplication q f) := rfl

theorem wall_transfer_pair (lc dc lm dm : ℝ) (q : CellCoeffs) (f g : CellL2) :
    inner ℝ (wallTransfer lc dc lm dm q f) g =
      inner ℝ (wallEmbedding lc dc (cellMultiplication q f)) (wallEmbedding lm dm g) := by
  change inner ℝ (ContinuousLinearMap.adjoint (wallEmbedding lm dm)
    (wallEmbedding lc dc (cellMultiplication q f))) g=_
  exact ContinuousLinearMap.adjoint_inner_left (wallEmbedding lm dm)
    g (wallEmbedding lc dc (cellMultiplication q f))

theorem wall_transfer_bound (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm) (q : CellCoeffs) (f : CellL2) :
    ‖wallTransfer lc dc lm dm q f‖ ≤ ‖q‖*‖f‖ := by
  let E := wallEmbedding lm dm
  have H : ‖E‖ ≤ 1 := E.opNorm_le_bound zero_le_one (fun x => by
    change ‖wallEmbedding lm dm x‖ ≤ 1*‖x‖; rw [one_mul,wall_embedding_norm lm dm hm])
  let y := wallEmbedding lc dc (cellMultiplication q f)
  have he : ‖ContinuousLinearMap.adjoint E‖ ≤ 1 := by simpa using H
  refine ((ContinuousLinearMap.adjoint E).le_opNorm y).trans ?_
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg y)).trans ?_
  rw [one_mul]
  change ‖wallEmbedding lc dc (cellMultiplication q f)‖ ≤ _
  rw [wall_embedding_norm lc dc hc]
  exact cell_product_bound q f

/-- Smooth cutoff in child coordinates, then physical embedding, then
restriction to the mother coordinates. The original p,dp,ddp are preserved. -/
theorem wall_transfer_cutoff_jet (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) {p dp ddp : CellL2}
    (h : CellZeroTraceJet p dp ddp) (q dq ddq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x) (hdq : ∀ x, HasDerivAt dq (ddq x) x) :
    CellZeroTraceJet
      (wallCoordinateTransfer lc dc lm dm (cellMulC q p))
      ((dm/dc) • wallCoordinateTransfer lc dc lm dm
        (cellMulC q dp+cellMulC dq p))
      ((dm/dc)^2 • wallCoordinateTransfer lc dc lm dm
        (cellMulC q ddp+(2:ℝ) • cellMulC dq dp+cellMulC ddq p)) :=
  wall_coordinate_zero_trace_jet lc dc lm dm hc hm hsub
    (zero_trace_jet_mul h q dq ddq hq hdq)

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- Same actual W, same curvature, one common null set for all instantaneous
nested physical walls and all cutoffs. This is purely spatial; differentiating
time-dependent walls is a separate theorem. -/
theorem clamped_curvature_physical_transfer_jet
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T, ∀ lc dc lm dm : ℝ, 0<dc → 0<dm →
      Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm) → ∀ q dq ddq : C(ℝ,ℝ),
      (∀ x, HasDerivAt q (dq x) x) → (∀ x, HasDerivAt dq (ddq x) x) →
      let p := W.path (projIcc 0 T.val T.property r)
      let dp := cellVolterra (W.curvature r)
      CellZeroTraceJet
        (wallCoordinateTransfer lc dc lm dm (cellMulC q p))
        ((dm/dc) • wallCoordinateTransfer lc dc lm dm
          (cellMulC q dp+cellMulC dq p))
        ((dm/dc)^2 • wallCoordinateTransfer lc dc lm dm
          (cellMulC q (W.curvature r)+(2:ℝ) • cellMulC dq dp+cellMulC ddq p)) := by
  filter_upwards [clamped_curvature_zero_trace_jet W] with r hr
  intro lc dc lm dm hc hm hsub q dq ddq hq hdq
  exact wall_transfer_cutoff_jet lc dc lm dm hc hm hsub hr q dq ddq hq hdq


/-- Canonical continuous representative of the actual coordinate transfer.
Only value traces are needed here; zero derivative traces are used by the
weak curvature theorem above, and by the separate moving-wall time law. -/
theorem wall_coordinate_on_continuous (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f : C(ℝ,ℝ))
    (h0 : f 0=0) (h1 : f 1=0) :
    wallCoordinateTransfer lc dc lm dm (cellRestrict f)=
      cellRestrict (wallMotherC lc dc lm dm f) := by
  apply ext_inner_right ℝ
  intro g
  rw [wall_coordinate_pair,
    ← wall_embedding_mother_representative lc dc lm dm hc hm hsub f h0 h1,
    wall_embedding_inner lm dm hm]

theorem wall_coordinate_representative_ae (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f : C(ℝ,ℝ))
    (h0 : f 0=0) (h1 : f 1=0) :
    (wallCoordinateTransfer lc dc lm dm (cellRestrict f) : ℝ → ℝ)=ᵐ[cellMeasure]
      fun y => (Real.sqrt dm*(Real.sqrt dc)⁻¹)*
        (Ioc (0:ℝ) 1).indicator (f : ℝ → ℝ) ((lm+dm*y-lc)/dc) := by
  rw [wall_coordinate_on_continuous lc dc lm dm hc hm hsub f h0 h1]
  filter_upwards [cell_restrict_ae (wallMotherC lc dc lm dm f)] with y hy
  rw [hy]
  change (Real.sqrt dm*(Real.sqrt dc)⁻¹)*wallClampedC f ((lm+dm*y-lc)/dc)=_
  rw [wall_clamped_eq_indicator f h0 h1]

/-- Reverse transfer is a restriction of the mother, not a reversed nesting
assertion. For a continuous mother its representative is the cross TEST. -/
theorem wall_coordinate_adjoint_on_continuous (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (g : C(ℝ,ℝ)) :
    ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) (cellRestrict g)=
      cellRestrict (wallCrossTest lc dc lm dm g) := by
  apply ext_inner_left ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,wall_coordinate_test lc dc lm dm hc hm hsub]


theorem wall_coordinate_on_supported (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f : C(ℝ,ℝ))
    (hz : ∀ x, x ∉ Ioo (0:ℝ) 1 → f x=0) :
    wallCoordinateTransfer lc dc lm dm (cellRestrict f)=
      cellRestrict (wallForwardC lc dc lm dm f) := by
  rw [wall_coordinate_on_continuous lc dc lm dm hc hm hsub f
    (hz 0 (by simp)) (hz 1 (by simp)),wall_mother_eq_forward lc dc lm dm f hz]

theorem wall_reverse_cutoff_test_pair (lc dc lm dm : ℝ) (Q : CellL2) (q g : C(ℝ,ℝ)) :
    inner ℝ (cellMulC q (ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) Q))
      (cellRestrict g)=
      inner ℝ Q (wallCoordinateTransfer lc dc lm dm (cellRestrict (q*g))) := by
  rw [cell_mulC_inner]
  exact ContinuousLinearMap.adjoint_inner_left (wallCoordinateTransfer lc dc lm dm)
    (cellRestrict (q*g)) Q

/-- Restriction of a weak mother path, multiplied by a genuine supported
child cutoff. This uses child ⊆ mother throughout, never the reverse. -/
theorem wall_reverse_cutoff_weak_derivative (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) {Q dQ : CellL2}
    (hQ : CellZeroTraceDerivative Q dQ) (q dq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x)
    (qz : ∀ x, x ∉ Ioo (0:ℝ) 1 → q x=0)
    (dqz : ∀ x, x ∉ Ioo (0:ℝ) 1 → dq x=0) :
    let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm)
    CellZeroTraceDerivative (cellMulC q (R Q))
      (cellMulC dq (R Q)+(dc/dm) • cellMulC q (R dQ)) := by
  intro R g dg hg
  have hp : ∀ x, HasDerivAt (q*g) ((dq*g+q*dg) x) x := fun x => (hq x).mul (hg x)
  have H := hQ (wallForwardC lc dc lm dm (q*g))
    ((dm/dc) • wallForwardC lc dc lm dm (dq*g+q*dg))
    (wall_forward_test_derivative lc dc lm dm (q*g) (dq*g+q*dg) hp)
  simp only [map_smul,map_add,inner_smul_right,inner_add_right] at H
  have Hq (a : C(ℝ,ℝ)) : cellRestrict (wallForwardC lc dc lm dm (q*a))=
      wallCoordinateTransfer lc dc lm dm (cellRestrict (q*a)) := by
    symm
    apply wall_coordinate_on_supported lc dc lm dm hc hm hsub
    intro x hx
    simp only [ContinuousMap.mul_apply,qz x hx,zero_mul]
  have Hdq (a : C(ℝ,ℝ)) : cellRestrict (wallForwardC lc dc lm dm (dq*a))=
      wallCoordinateTransfer lc dc lm dm (cellRestrict (dq*a)) := by
    symm
    apply wall_coordinate_on_supported lc dc lm dm hc hm hsub
    intro x hx
    simp only [ContinuousMap.mul_apply,dqz x hx,zero_mul]
  rw [Hdq,Hq,Hq] at H
  have hab : (dc/dm)*(dm/dc)=1 := by field_simp [hc.ne',hm.ne']
  have HH := congrArg (fun z : ℝ => (dc/dm)*z) H
  rw [← mul_assoc,hab,one_mul] at HH
  change inner ℝ (cellMulC q (ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) Q))
      (cellRestrict dg)=_
  rw [inner_add_left,real_inner_smul_left,wall_reverse_cutoff_test_pair,
    wall_reverse_cutoff_test_pair,wall_reverse_cutoff_test_pair]
  linarith

/-- Full reverse H² qualification for the compact-interior cutoff branch.
The three global jets vanish outside the child open cell. These support
hypotheses are explicit; merely double-zero endpoint data are not substituted
for global C² test regularity in this theorem. -/
theorem wall_reverse_cutoff_zero_trace_jet (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) {Q dQ ddQ : CellL2}
    (hQ : CellZeroTraceJet Q dQ ddQ) (q dq ddq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x) (hdq : ∀ x, HasDerivAt dq (ddq x) x)
    (qz : ∀ x, x ∉ Ioo (0:ℝ) 1 → q x=0)
    (dqz : ∀ x, x ∉ Ioo (0:ℝ) 1 → dq x=0)
    (ddqz : ∀ x, x ∉ Ioo (0:ℝ) 1 → ddq x=0) :
    let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm)
    CellZeroTraceJet (cellMulC q (R Q))
      (cellMulC dq (R Q)+(dc/dm) • cellMulC q (R dQ))
      (cellMulC ddq (R Q)+(2*(dc/dm)) • cellMulC dq (R dQ)+
        (dc/dm)^2 • cellMulC q (R ddQ)) := by
  intro R
  refine ⟨wall_reverse_cutoff_weak_derivative lc dc lm dm hc hm hsub hQ.1 q dq hq qz dqz,?_⟩
  have H := zero_trace_derivative_add
    (wall_reverse_cutoff_weak_derivative lc dc lm dm hc hm hsub hQ.1 dq ddq hdq dqz ddqz)
    (wall_zero_trace_derivative_smul
      (wall_reverse_cutoff_weak_derivative lc dc lm dm hc hm hsub hQ.2 q dq hq qz dqz) (dc/dm))
  have he : (cellMulC ddq (R Q)+(dc/dm) • cellMulC dq (R dQ))+
      (dc/dm) • (cellMulC dq (R dQ)+(dc/dm) • cellMulC q (R ddQ))=
      cellMulC ddq (R Q)+(2*(dc/dm)) • cellMulC dq (R dQ)+
        (dc/dm)^2 • cellMulC q (R ddQ) := by
    module
  rwa [he] at H


theorem wall_multiplier_pair (q : C(ℝ,ℝ)) (f g : CellL2) :
    inner ℝ (cellMulC q f) g=inner ℝ f (cellMulC q g) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_mulC_ae q f,cell_mulC_ae q g] with x hx hy
  simp only [hx,hy,Real.inner_apply]
  ring

/-- Identification with the exact adjoint of the originally defined
physical transfer, rather than a newly introduced reverse test. -/
theorem wall_transfer_adjoint_cutoff (lc dc lm dm : ℝ) (q : C(ℝ,ℝ)) (Q : CellL2) :
    ContinuousLinearMap.adjoint (wallTransfer lc dc lm dm
      ⟨fun y => q y.val,q.continuous.comp continuous_subtype_val⟩) Q=
      cellMulC q (ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) Q) := by
  apply ext_inner_right ℝ
  intro f
  rw [wall_multiplier_pair]
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
  rfl

end KS.Stability
