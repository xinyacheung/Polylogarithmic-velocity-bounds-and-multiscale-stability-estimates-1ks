import KS.Stability.Clamped.ReverseWallProfile
import KS.Stability.JointWalls.WallTransferPairing
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The actual spatial transfer agrees with the explicit C¹ profile of the
same zero-trace jet. Nesting and both positive widths are used here. -/
theorem coordinate_jet_profile (lm lc dm dc : C(ℝ,ℝ)) (r : ℝ)
    (hpos : 0<dm r ∧ 0<dc r)
    (hsub : Ioc (lc r) (lc r+dc r) ⊆ Ioc (lm r) (lm r+dm r))
    {p dp z : CellL2} (H : CellZeroTraceJet p dp z) :
    wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r) p=
      coeffToCell (wallJetProfile lm lc dm dc z r) := by
  have HR := zero_trace_jet_C1 H
  have hp : p=cellRestrict (jetRep z) :=
    Lp.ext (HR.valueRep.trans (cell_restrict_ae _).symm)
  have h0 := (HR.outside 0 (Or.inl le_rfl)).1
  have h1 := (HR.outside 1 (Or.inr le_rfl)).1
  have hf : wallClampedC (jetRep z)=jetRep z := by
    ext x
    rw [wall_clamped_eq_indicator _ h0 h1]
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem hx]
    · have ho : x ≤ 0 ∨ 1 ≤ x := by
        by_cases h : x ≤ 0
        · exact Or.inl h
        · exact Or.inr (le_of_not_ge (fun hh => hx ⟨lt_of_not_ge h,hh⟩))
      rw [indicator_of_notMem hx,(HR.outside x ho).1]
  rw [hp,wall_coordinate_on_continuous _ _ _ _ hpos.2 hpos.1 hsub _ h0 h1]
  apply Lp.ext
  filter_upwards [cell_restrict_ae (wallMotherC (lc r) (dc r) (lm r) (dm r) (jetRep z)),
    coeff_to_cell_ae (wallJetProfile lm lc dm dc z r),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with y hy hc hm
  rw [hy,hc]
  change (Real.sqrt (dm r)*(Real.sqrt (dc r))⁻¹)*
    wallClampedC (jetRep z) ((lm r+dm r*y-lc r)/dc r)=_
  rw [hf]
  simp only [coeffClip,wallJetProfile,ContinuousMap.coe_mk,
    clipToInterval,projIcc_of_mem zero_le_one ⟨hm.1.le,hm.2⟩,div_eq_mul_inv]

noncomputable def fixedCutWallOperator (lm lc dm dc : C(ℝ,ℝ))
    (q : C(ℝ,ℝ)) (t : ℝ) : CellL2 →L[ℝ] CellL2 :=
  (wallCoordinateTransfer (lc t) (dc t) (lm t) (dm t)).comp (cellMulC q)

noncomputable def fixedCutCurvature (q dq ddq : C(ℝ,ℝ))
    (p dp z : CellL2) : CellL2 :=
  cellMulC q z+(2:ℝ) • cellMulC dq dp+cellMulC ddq p

/-- The cutoff is fixed in CHILD REFERENCE coordinates. Thus M(t)=T₀(t)χ,
with no omitted χ_t term. The child slice itself remains fixed at r. -/
theorem fixed_cut_wall_hasDerivAt (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec A B r : ℝ) (hr : r ∈ Ioo A B)
    (hpos : ∀ t ∈ Icc A B,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc A B,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo A B,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t)
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    {p dp z : CellL2} (H : CellZeroTraceJet p dp z) :
    HasDerivAt (fun t => fixedCutWallOperator lm lc dm dc q t p)
      (coeffToCell (wallJetProfileD lm lc dm dc vm vc em ec
        (fixedCutCurvature q dq ddq p dp z) r)) r := by
  have HC := zero_trace_jet_mul H q dq ddq hq hdq
  have hD := wall_jet_L2_hasDerivAt lm lc dm dc vm vc em ec A B r hr hpos hw
    (fixedCutCurvature q dq ddq p dp z)
  apply hD.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
  exact coordinate_jet_profile lm lc dm dc t (hpos t ⟨ht.1.le,ht.2.le⟩)
    (hsub t ⟨ht.1.le,ht.2.le⟩) HC

/-- Uniform local domination for the REAL operator difference. The constant
precedes all child jets; the fixed cutoff enters through its complete curvature. -/
theorem fixed_cut_wall_difference_bound (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec A B : ℝ)
    (hpos : ∀ t ∈ Icc A B,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc A B,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (hw : ∀ t ∈ Ioo A B,HasDerivAt lm vm t ∧ HasDerivAt lc vc t ∧
      HasDerivAt dm em t ∧ HasDerivAt dc ec t) :
    ∃ C : ℝ,0≤C ∧ ∀ q dq ddq : C(ℝ,ℝ),
      (∀ x,HasDerivAt q (dq x) x) → (∀ x,HasDerivAt dq (ddq x) x) →
      ∀ p dp z : CellL2,CellZeroTraceJet p dp z →
      ∀ r ∈ Ioo A B,∀ u ∈ Ioo A B,
        ‖(u-r)⁻¹ • ((fixedCutWallOperator lm lc dm dc q u-
          fixedCutWallOperator lm lc dm dc q r) p)‖ ≤
            C*‖fixedCutCurvature q dq ddq p dp z‖ := by
  obtain ⟨C,hC,HC⟩ := wall_jet_strong_time_control lm lc dm dc vm vc em ec A B hpos hw
  refine ⟨C,hC,?_⟩
  intro q dq ddq hq hdq p dp z H r hr u hu
  have Hcut := zero_trace_jet_mul H q dq ddq hq hdq
  have h := (HC _ _ _ Hcut).2.2 r hr u hu
  have he (t : ℝ) (ht : t ∈ Ioo A B) := coordinate_jet_profile lm lc dm dc t
    (hpos t ⟨ht.1.le,ht.2.le⟩) (hsub t ⟨ht.1.le,ht.2.le⟩) Hcut
  change ‖(u-r)⁻¹ • (wallCoordinateTransfer (lc u) (dc u) (lm u) (dm u) (cellMulC q p)-
    wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r) (cellMulC q p))‖ ≤ _
  rw [he u hu,he r hr]
  exact h

/-- The curvature in the domination bound is a true L²-time quantity. -/
theorem fixed_cut_curvature_memLp (q dq ddq : C(ℝ,ℝ))
    (U dU Z : ℝ → CellL2) (μ : Measure ℝ)
    (hU : MemLp U 2 μ) (hdU : MemLp dU 2 μ) (hZ : MemLp Z 2 μ) :
    MemLp (fun r => fixedCutCurvature q dq ddq (U r) (dU r) (Z r)) 2 μ := by
  exact (((cellMulC q).comp_memLp' hZ).add
    (((cellMulC dq).comp_memLp' hdU).const_smul (2:ℝ))).add
      ((cellMulC ddq).comp_memLp' hU)

end KS.Stability
