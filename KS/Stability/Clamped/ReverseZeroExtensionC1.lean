import KS.Stability.Clamped.CurvatureSlicesTransferTraces
import KS.Stability.Clamped.Multiplication

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The continuous representative of the first primitive, before extension
from dense continuous inputs. The target carries the uniform norm. -/
noncomputable def volterraContinuousRaw : C(ℝ,ℝ) →ₗ[ℝ] CellCoeffs where
  toFun q := ⟨fun y => primitiveC q y.val,
    (primitiveC q).continuous.comp continuous_subtype_val⟩
  map_add' q r := by ext y; exact congrArg (fun f : C(ℝ,ℝ) => f y.val) (map_add primitiveC q r)
  map_smul' a q := by ext y; exact congrArg (fun f : C(ℝ,ℝ) => f y.val) (map_smul primitiveC a q)

theorem volterra_continuous_raw_bound (q : C(ℝ,ℝ)) :
    ‖volterraContinuousRaw q‖ ≤ 1*‖cellRestrict q‖ := by
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro y
  have H := primitive_square q.continuous y.property
  have hn : ‖cellRestrict q‖^2 = ∫ x in (0:ℝ)..1,(q x)^2 := by
    rw [← real_inner_self_eq_norm_sq,
      cell_inner_from_reps (cell_restrict_ae q).symm (cell_restrict_ae q).symm]
    simp only [sq]
  change ‖primitiveC q y.val‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Real.norm_eq_abs,sq_abs,hn]
  exact H

noncomputable def volterraContinuous : CellL2 →L[ℝ] CellCoeffs :=
  volterraContinuousRaw.extendOfNorm cellRestrict

theorem volterra_continuous_on_continuous (q : C(ℝ,ℝ)) :
    volterraContinuous (cellRestrict q)=volterraContinuousRaw q :=
  LinearMap.extendOfNorm_eq cell_restrict_dense ⟨1,volterra_continuous_raw_bound⟩ q

theorem volterra_continuous_bound (z : CellL2) :
    ‖volterraContinuous z‖ ≤ ‖z‖ := by
  simpa only [one_mul,volterraContinuous] using LinearMap.norm_extendOfNorm_apply_le
    (f := volterraContinuousRaw) cell_restrict_dense 1 volterra_continuous_raw_bound z

/-- Constant continuation is used only to construct the primitive. Under the
zero moment below both constants are zero, so it is the actual zero extension. -/
noncomputable def coeffClip (a : CellCoeffs) : C(ℝ,ℝ) :=
  ⟨fun x => a (clipToInterval x),a.continuous.comp (continuous_projIcc (h := zero_le_one))⟩

noncomputable def coeffToCell : CellCoeffs →L[ℝ] CellL2 :=
  (ContinuousLinearMap.apply ℝ CellL2 (cellRestrict cellOneC)).comp cellMultiplication

theorem coeff_to_cell_ae (a : CellCoeffs) :
    coeffToCell a =ᵐ[cellMeasure] coeffClip a := by
  filter_upwards [cell_product_ae a (cellRestrict cellOneC),
    cell_restrict_ae cellOneC] with x hx h1
  change cellProduct a (cellRestrict cellOneC) x = _
  rw [hx,h1]; simp only [cellOneC,coeffClip,ContinuousMap.coe_mk,mul_one]

theorem coeff_to_cell_eq (a : CellCoeffs) :
    coeffToCell a = cellRestrict (coeffClip a) := by
  apply Lp.ext
  exact (coeff_to_cell_ae a).trans (cell_restrict_ae _).symm

theorem volterra_continuous_rep (z : CellL2) :
    coeffToCell (volterraContinuous z)=cellVolterra z := by
  apply cell_restrict_dense.induction_on
    (p := fun z => coeffToCell (volterraContinuous z)=cellVolterra z) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro q
  rw [volterra_continuous_on_continuous,volterra_on_continuous]
  apply Lp.ext
  filter_upwards [coeff_to_cell_ae (volterraContinuousRaw q),
    cell_restrict_ae (primitiveC q),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx hq hmem
  rw [hx,hq]
  simp only [coeffClip, volterraContinuousRaw, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
  rw [show clipToInterval x=⟨x,hmem.1.le,hmem.2⟩ from projIcc_of_mem zero_le_one _]

theorem volterra_continuous_at_zero (z : CellL2) :
    volterraContinuous z ⟨0,by norm_num,by norm_num⟩=0 := by
  apply cell_restrict_dense.induction_on
    (p := fun z => volterraContinuous z ⟨0,by norm_num,by norm_num⟩=0) z
    (isClosed_eq (by fun_prop) continuous_const)
  intro q
  rw [volterra_continuous_on_continuous]
  change (∫ x in (0:ℝ)..0,q x)=0
  simp

theorem volterra_continuous_at_one (z : CellL2) :
    volterraContinuous z ⟨1,by norm_num,by norm_num⟩=
      inner ℝ z (cellRestrict cellOneC) := by
  apply cell_restrict_dense.induction_on
    (p := fun z => volterraContinuous z ⟨1,by norm_num,by norm_num⟩=
      inner ℝ z (cellRestrict cellOneC)) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro q
  rw [volterra_continuous_on_continuous,
    cell_inner_from_reps (cell_restrict_ae q).symm
      (cell_restrict_ae cellOneC).symm]
  change (∫ x in (0:ℝ)..1,q x)=∫ x in (0:ℝ)..1,q x*1
  simp




/-- The selected whole-line first primitive. -/
noncomputable def jetDRep (z : CellL2) : C(ℝ,ℝ) :=
  coeffClip (volterraContinuous z)

/-- The selected whole-line second primitive; differentiability is genuine
classical differentiability, including the two cell endpoints. -/
noncomputable def jetRep (z : CellL2) : C(ℝ,ℝ) :=
  primitiveC (jetDRep z)

theorem jet_rep_derivative (z : CellL2) (x : ℝ) :
    HasDerivAt (jetRep z) (jetDRep z x) x :=
  cell_primitive_deriv (jetDRep z).continuous x

theorem jet_rep_C1 (z : CellL2) : ContDiff ℝ 1 (jetRep z : ℝ → ℝ) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (jet_rep_derivative z x).differentiableAt,?_⟩
  have he : deriv (jetRep z : ℝ → ℝ)=jetDRep z :=
    funext (fun x => (jet_rep_derivative z x).deriv)
  rw [he]
  exact (jetDRep z).continuous

theorem jet_drep_ae (z : CellL2) :
    cellVolterra z =ᵐ[cellMeasure] jetDRep z := by
  rw [← volterra_continuous_rep]
  exact coeff_to_cell_ae _

theorem jet_rep_ae (z : CellL2) :
    cellVolterra (cellVolterra z) =ᵐ[cellMeasure] jetRep z := by
  have he : cellVolterra z=cellRestrict (jetDRep z) :=
    Lp.ext ((jet_drep_ae z).trans (cell_restrict_ae _).symm)
  rw [he,volterra_on_continuous]
  exact cell_restrict_ae _

theorem jet_rep_cell (z : CellL2) (y : Icc (0:ℝ) 1) :
    jetRep z y.val = volterraContinuous (cellVolterra z) y := by
  have he : cellVolterra z=cellRestrict (jetDRep z) :=
    Lp.ext ((jet_drep_ae z).trans (cell_restrict_ae _).symm)
  rw [he,volterra_continuous_on_continuous]
  rfl

theorem jet_drep_bound (z : CellL2) (x : ℝ) :
    ‖jetDRep z x‖ ≤ ‖z‖ :=
  ((volterraContinuous z).norm_coe_le_norm _).trans (volterra_continuous_bound z)

theorem jet_drep_left (z : CellL2) {x : ℝ} (hx : x ≤ 0) :
    jetDRep z x=0 := by
  change volterraContinuous z (clipToInterval x)=0
  rw [show clipToInterval x=⟨0,by norm_num,by norm_num⟩ from projIcc_of_le_left zero_le_one hx]
  exact volterra_continuous_at_zero z

theorem jet_drep_right (z : CellL2)
    (hm : inner ℝ z (cellRestrict cellOneC)=0) {x : ℝ} (hx : 1 ≤ x) :
    jetDRep z x=0 := by
  change volterraContinuous z (clipToInterval x)=0
  rw [show clipToInterval x=⟨1,by norm_num,by norm_num⟩ from projIcc_of_right_le zero_le_one hx,
    volterra_continuous_at_one,hm]

theorem jet_rep_left (z : CellL2) {x : ℝ} (hx : x ≤ 0) :
    jetRep z x=0 := by
  change (∫ y in (0:ℝ)..x,jetDRep z y)=0
  rw [intervalIntegral.integral_symm]
  have he : (∫ y in x..(0:ℝ),jetDRep z y)=∫ y in x..(0:ℝ),(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx] at hy
    exact jet_drep_left z hy.2
  rw [he]
  simp

theorem jet_rep_right (z : CellL2)
    (hm : inner ℝ z (cellRestrict cellOneC)=0)
    (hj : inner ℝ (cellVolterra z) (cellRestrict cellOneC)=0)
    {x : ℝ} (hx : 1 ≤ x) : jetRep z x=0 := by
  have h1 : jetRep z 1=0 := by
    rw [jet_rep_cell z ⟨1,by norm_num,by norm_num⟩,
      volterra_continuous_at_one,hj]
  have he : (∫ y in (1:ℝ)..x,jetDRep z y)=∫ y in (1:ℝ)..x,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx] at hy
    exact jet_drep_right z hm hy.1
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    ((jetDRep z).continuous.intervalIntegrable (μ := volume) 0 1)
    ((jetDRep z).continuous.intervalIntegrable (μ := volume) 1 x)
  change jetRep z 1+(∫ y in (1:ℝ)..x,jetDRep z y)=jetRep z x at hsum
  rw [h1,he] at hsum
  simpa only [intervalIntegral.integral_zero,add_zero] using hsum.symm

theorem jet_rep_bound (z : CellL2)
    (hm : inner ℝ z (cellRestrict cellOneC)=0)
    (hj : inner ℝ (cellVolterra z) (cellRestrict cellOneC)=0) (x : ℝ) :
    ‖jetRep z x‖ ≤ ‖z‖ := by
  by_cases h0 : x ≤ 0
  · rw [jet_rep_left z h0,norm_zero]; exact norm_nonneg _
  by_cases h1 : 1 ≤ x
  · rw [jet_rep_right z hm hj h1,norm_zero]; exact norm_nonneg _
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨(not_le.mp h0).le,(not_le.mp h1).le⟩
  rw [jet_rep_cell z ⟨x,hx⟩]
  exact ((volterraContinuous (cellVolterra z)).norm_coe_le_norm _).trans
    ((volterra_continuous_bound _).trans (volterra_bound z))

end KS.Stability

