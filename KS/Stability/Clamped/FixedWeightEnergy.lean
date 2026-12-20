import KS.Stability.JointWalls.WallTransferActualJets
import KS.Stability.Estimates.ChronologicalPhysicalLaws
import KS.Stability.Clamped.PhysicalEnergyBalance
import KS.Stability.Estimates.SameWindowPhysicalCancellation

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem symmetric_curvature_increment (K : CellL2 →L[ℝ] CellL2)
    (hK : ∀ x y,inner ℝ (K x) y=inner ℝ x (K y))
    (u v p q : CellL2) (hp : K u=curvatureReconstruct p)
    (hq : K v=curvatureReconstruct q) :
    inner ℝ v (K v)-inner ℝ u (K u)=
      inner ℝ (cellResolventD2 (v-u)) (q+p) := by
  have H := (ContinuousLinearMap.adjoint_inner_right cellResolventD2 (v-u) (q+p)).symm
  change inner ℝ (cellResolventD2 (v-u)) (q+p)=inner ℝ (v-u) (curvatureReconstruct (q+p)) at H
  rw [map_add,← hq,← hp] at H
  simp only [inner_sub_left,inner_add_right] at H ⊢
  have hc := (real_inner_comm (K u) v).trans (hK u v)
  linarith only [H,hc]

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
  (W : ClampedEvolution φ hφ s l d v e M f)
  (q dq ddq : C(ℝ,ℝ))

theorem fixed_clm_time_memLp (K : CellL2 →L[ℝ] CellL2)
    (u : ℝ → CellL2) (hu : MemLp u 2 (timeMeasure T)) :
    MemLp (fun r => K (u r)) 2 (timeMeasure T) := by
  apply time_family_memLp (fun _ => K) (K.continuous.comp continuous_snd) ‖K‖ _ u hu
  exact fun _ z => K.le_opNorm z

noncomputable def fixedWeightCurvatureProfile (r : ℝ) : CellL2 :=
  cellMulC q (W.curvature r)+(2:ℝ) • cellMulC dq (cellVolterra (W.curvature r))+
    cellMulC ddq (W.path (projIcc 0 T.val T.property r))

theorem fixed_weight_curvature_memLp :
    MemLp (fixedWeightCurvatureProfile W q dq ddq) 2 (timeMeasure T) := by
  have h1 : MemLp (fun r => cellMulC q (W.curvature r)) 2 (timeMeasure T) :=
    fixed_clm_time_memLp (cellMulC q) W.curvature (Lp.memLp W.curvature)
  have h2 : MemLp (fun r => cellMulC dq (cellVolterra (W.curvature r))) 2 (timeMeasure T) :=
    fixed_clm_time_memLp (cellMulC dq) _ (time_volterra_memLp _ (Lp.memLp W.curvature))
  have h3 : MemLp (fun r => cellMulC ddq (W.path (projIcc 0 T.val T.property r))) 2 (timeMeasure T) :=
    fixed_clm_time_memLp (cellMulC ddq) _ (actual_clamped_path_memLp W)
  exact (h1.add (h2.const_smul (2:ℝ))).add h3

noncomputable def fixedWeightCurvature : Lp CellL2 2 (volume : Measure ℝ) :=
  timeExtend ((fixed_weight_curvature_memLp W q dq ddq).toLp _)

theorem fixed_weight_curvature_ae :
    fixedWeightCurvature W q dq ddq =ᵐ[timeMeasure T]
      fixedWeightCurvatureProfile W q dq ddq :=
  (time_extend_restrict _).trans (fixed_weight_curvature_memLp W q dq ddq).coeFn_toLp

theorem fixed_weight_reconstruct
    (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    ∀ᵐ r ∂timeMeasure T,
      cellMulC q (W.path (projIcc 0 T.val T.property r))=
        curvatureReconstruct (fixedWeightCurvature W q dq ddq r) := by
  filter_upwards [clamped_curvature_cutoff_jet W,
    fixed_weight_curvature_ae W q dq ddq] with r hj hr
  rw [hr]
  exact (zero_jet_reconstruction (hj q dq ddq hq hdq)).symm

theorem actual_fixed_weight_increment
    (hd : ∀ t,0<d t) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    let Z := fixedWeightCurvature W q dq ddq
    let U := fun r => W.path (projIcc 0 T.val T.property r)
    ∀ h : ℝ,∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T.val → r+h ∈ Ioc 0 T.val →
      inner ℝ (U (r+h)) (cellMulC q (U (r+h)))-inner ℝ (U r) (cellMulC q (U r))=
        inner ℝ (∫ t in r..(r+h),F t) (Z (r+h)+Z r) := by
  intro F Z U h
  have HF := (forward_chronological_form φ hφ s l d hd v e M f W b c hc).1
  have hz : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T.val →
      cellMulC q (U r)=curvatureReconstruct (Z r) :=
    (ae_restrict_iff' measurableSet_Ioc).mp (fixed_weight_reconstruct W q dq ddq hq hdq)
  have shifted := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae hz
  filter_upwards [hz,shifted] with r hr hs
  intro h0 h1
  have K := symmetric_curvature_increment (cellMulC q) (mulC_pair_swap q)
    (U r) (U (r+h)) (Z r) (Z (r+h)) (hr h0) (hs h1)
  have hi : cellResolventD2 (U (r+h)-U r)=∫ t in r..(r+h),F t := by
    dsimp only [U]
    rw [projIcc_of_mem T.property (mem_Icc_of_Ioc h1),projIcc_of_mem T.property (mem_Icc_of_Ioc h0)]
    exact HF ⟨r,mem_Icc_of_Ioc h0⟩ ⟨r+h,mem_Icc_of_Ioc h1⟩
  rwa [hi] at K

theorem actual_fixed_weight_energy
    (hs : 0<s) (hd : ∀ t,0<d t) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    let Z := fixedWeightCurvature W q dq ddq
    let U := fun r => W.path (projIcc 0 T.val T.property r)
    let E := fun r => inner ℝ (U r) (cellMulC q (U r))
    ∀ a b : ℝ,0≤a → a≤b → b<T.val → E b-E a=∫ r in a..b,inner ℝ (F r) ((Z+Z) r) := by
  intro F Z U E
  let K := cellMulC q
  obtain ⟨B,hB,hbound⟩ := (physical_green_trace φ hφ s l d hd v e M f W b c hc).bounded
  have hm : AEStronglyMeasurable E volume := by
    let : SecondCountableTopology CellL2 := cell_second_countable
    let : MeasurableSpace CellL2 := borel _
    let : BorelSpace CellL2 := ⟨rfl⟩
    have hu := (measurable_of_weak_continuous U
      (fun z => (W.weakContinuous z).comp continuous_projIcc)).stronglyMeasurable
    exact (hu.inner (K.continuous.comp_stronglyMeasurable hu)).aestronglyMeasurable
  have hi (a b : ℝ) : IntervalIntegrable E volume a b := by
    apply intervalIntegrable_iff.mpr
    apply Measure.integrableOn_of_bounded (M := B*(‖K‖*B)) measure_Ioc_lt_top.ne hm
    apply Eventually.of_forall
    intro r
    exact (norm_inner_le_norm (𝕜 := ℝ) (U r) (K (U r))).trans
      (mul_le_mul (hbound _) ((K.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg K))) (norm_nonneg _) hB)
  have he (a : ℝ) (ha : 0≤a) (ht : a<T.val) : ContinuousWithinAt E (Ioi a) a := by
    have H := clamped_physical_right_trace φ hφ s hs l d hd v e M f W a ha ht
    exact (continuous_id.inner K.continuous).continuousAt.comp_continuousWithinAt H
  intro a b' ha hab hb
  exact interior_energy_balance E F Z T.val a b' ha hab hb hm hi
    (he a ha (hab.trans_lt hb)) (he b' (ha.trans hab) hb)
    (actual_fixed_weight_increment W q dq ddq hd b c hc hq hdq)

end KS.Stability
