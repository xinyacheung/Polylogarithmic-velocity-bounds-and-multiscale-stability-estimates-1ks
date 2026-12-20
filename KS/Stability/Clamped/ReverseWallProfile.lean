import KS.Stability.Clamped.ReverseZeroExtensionJet
import KS.Stability.JointWalls.WallRelativeDerivative
import KS.Stability.JointWalls.WallProfileTimeDerivative
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Explicit pullback of a fixed genuine child jet to the mother reference cell. -/
noncomputable def wallJetProfile (lm lc dm dc : C(ℝ,ℝ))
    (z : CellL2) (t : ℝ) : CellCoeffs :=
  ⟨fun y => (Real.sqrt (dm t)/Real.sqrt (dc t))*
    jetRep z ((lm t+dm t*y.val-lc t)/dc t), by
    apply continuous_const.mul
    exact (jetRep z).continuous.comp
      (((continuous_const.add (continuous_const.mul continuous_subtype_val)).sub continuous_const).div_const _)⟩

/-- Both wall speeds and both dilation rates are retained; this is a derivative
at fixed mother coordinate, not at a fixed physical point. -/
noncomputable def wallJetProfileD (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec : ℝ) (z : CellL2) (t : ℝ) : CellCoeffs :=
  ⟨fun y => let x := (lm t+dm t*y.val-lc t)/dc t
    (Real.sqrt (dm t)/Real.sqrt (dc t))*
      ((em/(2*dm t)-ec/(2*dc t))*jetRep z x+
        ((vm+em*y.val-vc-ec*x)/dc t)*jetDRep z x), by
    dsimp only
    have hx : Continuous (fun y : Icc (0:ℝ) 1 => (lm t+dm t*y.val-lc t)/dc t) :=
      ((continuous_const.add (continuous_const.mul continuous_subtype_val)).sub continuous_const).div_const _
    exact continuous_const.mul ((continuous_const.mul ((jetRep z).continuous.comp hx)).add
      ((((continuous_const.add (continuous_const.mul continuous_subtype_val)).sub continuous_const).sub
        (continuous_const.mul hx)).div_const _ |>.mul ((jetDRep z).continuous.comp hx)))⟩

/-- A compact positive-width time slab supplies a globally continuous extension
of the derivative field. No differentiability of a clipped time map is used. -/
theorem wall_jet_D_clip_continuous (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec a b : ℝ) (hab : a ≤ b)
    (hpos : ∀ r ∈ Icc a b,0<dm r ∧ 0<dc r) (z : CellL2) :
    Continuous (fun r => wallJetProfileD lm lc dm dc vm vc em ec z
      (projIcc a b hab r).val) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let r := fun p : ℝ × Icc (0:ℝ) 1 => (projIcc a b hab p.1).val
  have hr : Continuous r := continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hlm := lm.continuous.comp hr
  have hlc := lc.continuous.comp hr
  have hdm := dm.continuous.comp hr
  have hdc := dc.continuous.comp hr
  have hdn (p : ℝ × Icc (0:ℝ) 1) : dc (r p) ≠ 0 := (hpos _ (projIcc a b hab p.1).property).2.ne'
  have hmn (p : ℝ × Icc (0:ℝ) 1) : dm (r p) ≠ 0 := (hpos _ (projIcc a b hab p.1).property).1.ne'
  have hy : Continuous (fun p : ℝ × Icc (0:ℝ) 1 => p.2.val) := continuous_subtype_val.comp continuous_snd
  let x := fun p : ℝ × Icc (0:ℝ) 1 => (lm (r p)+dm (r p)*p.2.val-lc (r p))/dc (r p)
  have hx : Continuous x := ((hlm.add (hdm.mul hy)).sub hlc).div hdc hdn
  have hη : Continuous (fun p : ℝ × Icc (0:ℝ) 1 => Real.sqrt (dm (r p))/Real.sqrt (dc (r p))) :=
    hdm.sqrt.div hdc.sqrt (fun p => (Real.sqrt_pos.mpr (hpos _ (projIcc a b hab p.1).property).2).ne')
  have hβ : Continuous (fun p : ℝ × Icc (0:ℝ) 1 => em/(2*dm (r p))-ec/(2*dc (r p))) :=
    (continuous_const.div (continuous_const.mul hdm) (fun p => mul_ne_zero (by norm_num) (hmn p))).sub
      (continuous_const.div (continuous_const.mul hdc) (fun p => mul_ne_zero (by norm_num) (hdn p)))
  have hγ : Continuous (fun p : ℝ × Icc (0:ℝ) 1 => (vm+em*p.2.val-vc-ec*x p)/dc (r p)) :=
    (((continuous_const.add (continuous_const.mul hy)).sub continuous_const).sub
      (continuous_const.mul hx)).div hdc hdn
  exact hη.mul ((hβ.mul ((jetRep z).continuous.comp hx)).add
    (hγ.mul ((jetDRep z).continuous.comp hx)))

theorem wall_jet_profile_hasDerivAt (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec a b t : ℝ) (ht : t ∈ Ioo a b)
    (hpos : ∀ r ∈ Icc a b,0<dm r ∧ 0<dc r)
    (hw : ∀ r ∈ Ioo a b, HasDerivAt lm vm r ∧ HasDerivAt lc vc r ∧
      HasDerivAt dm em r ∧ HasDerivAt dc ec r) (z : CellL2) :
    HasDerivAt (wallJetProfile lm lc dm dc z)
      (wallJetProfileD lm lc dm dc vm vc em ec z t) t := by
  let D := fun r => wallJetProfileD lm lc dm dc vm vc em ec z
    (projIcc a b (le_trans ht.1.le ht.2.le) r).val
  have hd : Continuous D := wall_jet_D_clip_continuous lm lc dm dc vm vc em ec a b _ hpos z
  have H := wall_profile_time_derivative (wallJetProfile lm lc dm dc z) D a b t ht hd
  have he : D t=wallJetProfileD lm lc dm dc vm vc em ec z t := by
    dsimp only [D]; rw [projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
  rw [← he]
  apply H
  intro r hr y
  obtain ⟨hm,hc,hmd,hcd⟩ := hw r hr
  have hpr := hpos r ⟨hr.1.le,hr.2.le⟩
  have hF := relative_wall_derivative lm lc dm dc (jetRep z) r y.val vm vc em ec
    hm hc hmd hcd hpr.1 hpr.2 (jet_rep_derivative z _).differentiableAt
  dsimp only [D]
  rw [projIcc_of_mem _ ⟨hr.1.le,hr.2.le⟩]
  simpa only [wallJetProfile,wallJetProfileD,ContinuousMap.coe_mk,
    (jet_rep_derivative z _).deriv] using hF

/-- Strong derivative in the actual cell L² space, obtained by applying the
bounded restriction map to the compact-uniform derivative. -/
theorem wall_jet_L2_hasDerivAt (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec a b t : ℝ) (ht : t ∈ Ioo a b)
    (hpos : ∀ r ∈ Icc a b,0<dm r ∧ 0<dc r)
    (hw : ∀ r ∈ Ioo a b, HasDerivAt lm vm r ∧ HasDerivAt lc vc r ∧
      HasDerivAt dm em r ∧ HasDerivAt dc ec r) (z : CellL2) :
    HasDerivAt (fun r => coeffToCell (wallJetProfile lm lc dm dc z r))
      (coeffToCell (wallJetProfileD lm lc dm dc vm vc em ec z t)) t := by
  exact coeffToCell.hasFDerivAt.comp_hasDerivAt t
    (wall_jet_profile_hasDerivAt lm lc dm dc vm vc em ec a b t ht hpos hw z)

/-- This compact-slab constant depends on the walls and speeds only. In
particular it is selected before the child jet or its curvature is supplied. -/
theorem wall_coefficient_bound (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec a b : ℝ) (hpos : ∀ r ∈ Icc a b,0<dm r ∧ 0<dc r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc a b,∀ y : Icc (0:ℝ) 1,
      |Real.sqrt (dm r)/Real.sqrt (dc r)| *
        (|em/(2*dm r)-ec/(2*dc r)|+
          |(vm+em*y.val-vc-ec*((lm r+dm r*y.val-lc r)/dc r))/dc r|) ≤ C := by
  let X := Icc a b × Icc (0:ℝ) 1
  have hr : Continuous (fun p : X => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : X => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hlm := lm.continuous.comp hr
  have hlc := lc.continuous.comp hr
  have hdm := dm.continuous.comp hr
  have hdc := dc.continuous.comp hr
  have hdn (p : X) : dc p.1.val ≠ 0 := (hpos _ p.1.property).2.ne'
  have hmn (p : X) : dm p.1.val ≠ 0 := (hpos _ p.1.property).1.ne'
  let x := fun p : X => (lm p.1.val+dm p.1.val*p.2.val-lc p.1.val)/dc p.1.val
  have hx : Continuous x := ((hlm.add (hdm.mul hy)).sub hlc).div hdc hdn
  have hη : Continuous (fun p : X => Real.sqrt (dm p.1.val)/Real.sqrt (dc p.1.val)) :=
    hdm.sqrt.div hdc.sqrt (fun p => (Real.sqrt_pos.mpr (hpos _ p.1.property).2).ne')
  have hβ : Continuous (fun p : X => em/(2*dm p.1.val)-ec/(2*dc p.1.val)) :=
    (continuous_const.div (continuous_const.mul hdm) (fun p => mul_ne_zero (by norm_num) (hmn p))).sub
      (continuous_const.div (continuous_const.mul hdc) (fun p => mul_ne_zero (by norm_num) (hdn p)))
  have hγ : Continuous (fun p : X => (vm+em*p.2.val-vc-ec*x p)/dc p.1.val) :=
    (((continuous_const.add (continuous_const.mul hy)).sub continuous_const).sub
      (continuous_const.mul hx)).div hdc hdn
  let K : C(X,ℝ) := ⟨fun p => |Real.sqrt (dm p.1.val)/Real.sqrt (dc p.1.val)| *
    (|em/(2*dm p.1.val)-ec/(2*dc p.1.val)|+
      |(vm+em*p.2.val-vc-ec*x p)/dc p.1.val|), hη.abs.mul (hβ.abs.add hγ.abs)⟩
  refine ⟨‖K‖,norm_nonneg _,?_⟩
  intro r hr y
  exact (le_abs_self (K (⟨r,hr⟩,y))).trans (K.norm_coe_le_norm (⟨r,hr⟩,y))

theorem wall_jet_D_bound (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec r C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ y : Icc (0:ℝ) 1, |Real.sqrt (dm r)/Real.sqrt (dc r)| *
      (|em/(2*dm r)-ec/(2*dc r)|+
        |(vm+em*y.val-vc-ec*((lm r+dm r*y.val-lc r)/dc r))/dc r|) ≤ C)
    {p dp z : CellL2} (H : C1ZeroExtension p dp z) :
    ‖wallJetProfileD lm lc dm dc vm vc em ec z r‖ ≤ C*‖z‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).mpr
  intro y
  let η := Real.sqrt (dm r)/Real.sqrt (dc r)
  let x := (lm r+dm r*y.val-lc r)/dc r
  let β := em/(2*dm r)-ec/(2*dc r)
  let γ := (vm+em*y.val-vc-ec*x)/dc r
  change ‖η*(β*jetRep z x+γ*jetDRep z x)‖ ≤ _
  calc
    _ ≤ |η| *(|β| *‖jetRep z x‖+|γ| *‖jetDRep z x‖) := by
      rw [norm_mul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [norm_mul,Real.norm_eq_abs] using norm_add_le (β*jetRep z x) (γ*jetDRep z x)
    _ ≤ |η| *(|β| *‖z‖+|γ| *‖z‖) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (H.valueBound x) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (H.derivativeBound x) (abs_nonneg _))) (abs_nonneg _)
    _ = (|η| *(|β|+|γ|))*‖z‖ := by ring
    _ ≤ C*‖z‖ := mul_le_mul_of_nonneg_right (hc y) (norm_nonneg _)

/-- A fixed compact positive-width slab gives strong L² differentiation and a
uniform local difference-quotient majorant. The constant is independent of
all jets and is not asserted to be uniform for collapsing wall widths. -/
theorem wall_jet_strong_time_control (lm lc dm dc : C(ℝ,ℝ))
    (vm vc em ec a b : ℝ)
    (hpos : ∀ r ∈ Icc a b,0<dm r ∧ 0<dc r)
    (hw : ∀ r ∈ Ioo a b, HasDerivAt lm vm r ∧ HasDerivAt lc vc r ∧
      HasDerivAt dm em r ∧ HasDerivAt dc ec r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p dp z : CellL2, CellZeroTraceJet p dp z →
      (∀ t ∈ Ioo a b, HasDerivAt
        (fun r => coeffToCell (wallJetProfile lm lc dm dc z r))
        (coeffToCell (wallJetProfileD lm lc dm dc vm vc em ec z t)) t) ∧
      (∀ t ∈ Ioo a b,∀ u ∈ Ioo a b,
        ‖coeffToCell (wallJetProfile lm lc dm dc z u)-
          coeffToCell (wallJetProfile lm lc dm dc z t)‖ ≤ C*‖z‖*‖u-t‖) ∧
      (∀ t ∈ Ioo a b,∀ u ∈ Ioo a b,
        ‖(u-t)⁻¹ • (coeffToCell (wallJetProfile lm lc dm dc z u)-
          coeffToCell (wallJetProfile lm lc dm dc z t))‖ ≤ C*‖z‖) := by
  obtain ⟨K,hK,hbound⟩ := wall_coefficient_bound lm lc dm dc vm vc em ec a b hpos
  let C := ‖coeffToCell‖*K
  have hC : 0 ≤ C := mul_nonneg coeffToCell.opNorm_nonneg hK
  refine ⟨C,hC,?_⟩
  intro p dp z H
  have Hrep := zero_trace_jet_C1 H
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :=
    wall_jet_L2_hasDerivAt lm lc dm dc vm vc em ec a b t ht hpos hw z
  have hb (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖coeffToCell (wallJetProfileD lm lc dm dc vm vc em ec z t)‖ ≤ C*‖z‖ := by
    have hb' := wall_jet_D_bound lm lc dm dc vm vc em ec t K hK
      (hbound t ⟨ht.1.le,ht.2.le⟩) Hrep
    exact (coeffToCell.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hb' (norm_nonneg _)).trans (by dsimp only [C]; rw [mul_assoc]))
  have hi (t : ℝ) (ht : t ∈ Ioo a b) (u : ℝ) (hu : u ∈ Ioo a b) :
      ‖coeffToCell (wallJetProfile lm lc dm dc z u)-
        coeffToCell (wallJetProfile lm lc dm dc z t)‖ ≤ C*‖z‖*‖u-t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt) hb (convex_Ioo a b) ht hu
  refine ⟨hd,hi,?_⟩
  intro t ht u hu
  by_cases he : u=t
  · subst u; simp only [sub_self,inv_zero,zero_smul,norm_zero]; exact mul_nonneg hC (norm_nonneg _)
  have hn : ‖u-t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  rw [norm_smul,norm_inv]
  calc
    _ ≤ ‖u-t‖⁻¹*(C*‖z‖*‖u-t‖) :=
      mul_le_mul_of_nonneg_left (hi t ht u hu) (inv_nonneg.mpr (norm_nonneg _))
    _ = C*‖z‖ := by field_simp

noncomputable def wallAffineC (a v : ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => a+v*t,continuous_const.add (continuous_const.mul continuous_id)⟩

theorem wall_affineC_derivative (a v t : ℝ) :
    HasDerivAt (wallAffineC a v) v t := by
  simpa only [wallAffineC,ContinuousMap.coe_mk,id_eq,mul_one] using
    ((hasDerivAt_id t).const_mul v).const_add a

/-- In particular, the wall-derivative premises are unconditional for actual
affine walls. Only positivity on the specified compact slab is required. -/
theorem affine_wall_jet_strong_time_control
    (lm lc dm dc vm vc em ec a b : ℝ)
    (hpos : ∀ r ∈ Icc a b,0<dm+em*r ∧ 0<dc+ec*r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p dp z : CellL2, CellZeroTraceJet p dp z →
      (∀ t ∈ Ioo a b, HasDerivAt
        (fun r => coeffToCell (wallJetProfile (wallAffineC lm vm)
          (wallAffineC lc vc) (wallAffineC dm em) (wallAffineC dc ec) z r))
        (coeffToCell (wallJetProfileD (wallAffineC lm vm)
          (wallAffineC lc vc) (wallAffineC dm em) (wallAffineC dc ec) vm vc em ec z t)) t) ∧
      (∀ t ∈ Ioo a b,∀ u ∈ Ioo a b,
        ‖coeffToCell (wallJetProfile (wallAffineC lm vm)
          (wallAffineC lc vc) (wallAffineC dm em) (wallAffineC dc ec) z u)-
          coeffToCell (wallJetProfile (wallAffineC lm vm)
            (wallAffineC lc vc) (wallAffineC dm em) (wallAffineC dc ec) z t)‖ ≤ C*‖z‖*‖u-t‖) ∧
      (∀ t ∈ Ioo a b,∀ u ∈ Ioo a b,
        ‖(u-t)⁻¹ • (coeffToCell (wallJetProfile (wallAffineC lm vm)
          (wallAffineC lc vc) (wallAffineC dm em) (wallAffineC dc ec) z u)-
          coeffToCell (wallJetProfile (wallAffineC lm vm)
            (wallAffineC lc vc) (wallAffineC dm em) (wallAffineC dc ec) z t))‖ ≤ C*‖z‖) := by
  apply wall_jet_strong_time_control
    (wallAffineC lm vm) (wallAffineC lc vc) (wallAffineC dm em) (wallAffineC dc ec)
    vm vc em ec a b hpos
  intro r _
  exact ⟨wall_affineC_derivative lm vm r,wall_affineC_derivative lc vc r,
    wall_affineC_derivative dm em r,wall_affineC_derivative dc ec r⟩

end KS.Stability

