import KS.Stability.Clamped.ReverseRightTrace
import KS.Stability.Clamped.FixedWeightEnergy
import KS.Stability.Clamped.ReverseZeroExtensionJet

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {g : CellL2}
  (W : ReverseClampedEvolution φ hφ s l d v e M g)
  (q dq ddq : C(ℝ,ℝ))

noncomputable def reverseWeightCurvatureProfile (r : ℝ) : CellL2 :=
  cellMulC q (W.ageCurvature r)+(2:ℝ) • cellMulC dq (cellVolterra (W.ageCurvature r))+
    cellMulC ddq (W.agePath (projIcc 0 T.val T.property r))

theorem reverse_age_path_memLp :
    MemLp (fun r => W.agePath (projIcc 0 T.val T.property r)) 2 (timeMeasure T) := by
  exact (curvatureReconstruct.comp_memLp W.ageCurvature).ae_eq W.toCurvaturePath.reconstruction

theorem reverse_weight_curvature_memLp :
    MemLp (reverseWeightCurvatureProfile W q dq ddq) 2 (timeMeasure T) := by
  have h1 := fixed_clm_time_memLp (cellMulC q) W.ageCurvature (Lp.memLp W.ageCurvature)
  have h2 := fixed_clm_time_memLp (cellMulC dq) _ (time_volterra_memLp _ (Lp.memLp W.ageCurvature))
  have h3 := fixed_clm_time_memLp (cellMulC ddq) _ (reverse_age_path_memLp W)
  exact (h1.add (h2.const_smul (2:ℝ))).add h3

noncomputable def reverseWeightCurvature : Lp CellL2 2 (volume : Measure ℝ) :=
  timeExtend ((reverse_weight_curvature_memLp W q dq ddq).toLp _)

theorem reverse_weight_curvature_ae :
    reverseWeightCurvature W q dq ddq =ᵐ[timeMeasure T]
      reverseWeightCurvatureProfile W q dq ddq :=
  (time_extend_restrict _).trans (reverse_weight_curvature_memLp W q dq ddq).coeFn_toLp

theorem reverse_weight_reconstruct
    (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    ∀ᵐ r ∂timeMeasure T,
      cellMulC q (W.agePath (projIcc 0 T.val T.property r))=
        curvatureReconstruct (reverseWeightCurvature W q dq ddq r) := by
  filter_upwards [W.toCurvaturePath.zero_trace_jet,
    reverse_weight_curvature_ae W q dq ddq] with r hj hr
  rw [hr]
  exact (zero_jet_reconstruction (zero_trace_jet_mul hj q dq ddq hq hdq)).symm

/-- The actual AGE force of the original reverse path; there is no reflected
KS background assumption and no inference from a terminal operator alone. -/
theorem reverse_fixed_weight_increment
    (hd : ∀ t,0<d t) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    let B := explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c
    let F := globalOperatorForce B W.ageCurvature
    let Z := reverseWeightCurvature W q dq ddq
    let U := fun r => W.agePath (projIcc 0 T.val T.property r)
    ∀ h : ℝ,∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T.val → r+h ∈ Ioc 0 T.val →
      inner ℝ (U (r+h)) (cellMulC q (U (r+h)))-inner ℝ (U r) (cellMulC q (U r))=
        inner ℝ (∫ t in r..(r+h),F t) (Z (r+h)+Z r) := by
  intro B F Z U h
  have H := (reverse_explicit_bilinear_time_law φ hφ s l d hd v e M g W b c hc).2.1
  have HF := global_force_increment B W.ageCurvature W.agePath g H
  have hz : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T.val →
      cellMulC q (U r)=curvatureReconstruct (Z r) :=
    (ae_restrict_iff' measurableSet_Ioc).mp (reverse_weight_reconstruct W q dq ddq hq hdq)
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

/-- Actual reverse weighted energy on every true interior AGE interval,
including the original age-zero strong terminal trace. -/
theorem reverse_fixed_weight_energy
    (hs : 0<s) (hd : ∀ t,0<d t) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    let B := explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c
    let F := globalOperatorForce B W.ageCurvature
    let Z := reverseWeightCurvature W q dq ddq
    let U := fun r => W.agePath (projIcc 0 T.val T.property r)
    let E := fun r => inner ℝ (U r) (cellMulC q (U r))
    ∀ a b : ℝ,0≤a → a≤b → b<T.val → E b-E a=∫ r in a..b,inner ℝ (F r) ((Z+Z) r) := by
  intro B F Z U E
  let K := cellMulC q
  obtain ⟨C,hC,hbound⟩ := (reverse_green_trace φ hφ s l d hd v e M g W b c hc).bounded
  have hm : AEStronglyMeasurable E volume := by
    let : SecondCountableTopology CellL2 := cell_second_countable
    let : MeasurableSpace CellL2 := borel _
    let : BorelSpace CellL2 := ⟨rfl⟩
    have hu := (measurable_of_weak_continuous U
      (fun z => (W.weakContinuous z).comp continuous_projIcc)).stronglyMeasurable
    exact (hu.inner (K.continuous.comp_stronglyMeasurable hu)).aestronglyMeasurable
  have hi (a b : ℝ) : IntervalIntegrable E volume a b := by
    apply intervalIntegrable_iff.mpr
    apply Measure.integrableOn_of_bounded (M := C*(‖K‖*C)) measure_Ioc_lt_top.ne hm
    apply Eventually.of_forall
    intro r
    exact (norm_inner_le_norm (𝕜 := ℝ) (U r) (K (U r))).trans
      (mul_le_mul (hbound _) ((K.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg K))) (norm_nonneg _) hC)
  have he (a : ℝ) (ha : 0≤a) (ht : a<T.val) : ContinuousWithinAt E (Ioi a) a := by
    have H := reverse_age_right_trace φ hφ s hs l d hd v e M g W a ha ht
    exact (continuous_id.inner K.continuous).continuousAt.comp_continuousWithinAt H
  intro a b' ha hab hb
  exact interior_energy_balance E F Z T.val a b' ha hab hb hm hi
    (he a ha (hab.trans_lt hb)) (he b' (ha.trans hab) hb)
    (reverse_fixed_weight_increment W q dq ddq hd b c hc hq hdq)

end KS.Stability
