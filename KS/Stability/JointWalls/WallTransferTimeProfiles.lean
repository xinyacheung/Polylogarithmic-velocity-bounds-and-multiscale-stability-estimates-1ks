import KS.Stability.JointWalls.WallTransferContinuity

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

/-- Strongly continuous, uniformly bounded operator families act on the
actual Bochner L² representative. Operator-norm continuity is not assumed. -/
theorem time_family_memLp (A : TimeInterval T → CellL2 →L[ℝ] CellL2)
    (hA : Continuous (fun p : TimeInterval T × CellL2 => A p.1 p.2))
    (K : ℝ) (hb : ∀ t z,‖A t z‖ ≤ K*‖z‖) (u : ℝ → CellL2)
    (hu : MemLp u 2 (timeMeasure T)) :
    MemLp (fun r => A (projIcc 0 T.val T.property r) (u r)) 2 (timeMeasure T) := by
  have ht : AEStronglyMeasurable (projIcc 0 T.val T.property) (timeMeasure T) :=
    continuous_projIcc.aestronglyMeasurable
  exact hu.of_le_mul (hA.comp_aestronglyMeasurable (ht.prodMk hu.aestronglyMeasurable))
    (Eventually.of_forall (fun r => hb _ _))

theorem time_scalar_memLp (a : C(TimeInterval T,ℝ)) (u : ℝ → CellL2)
    (hu : MemLp u 2 (timeMeasure T)) :
    MemLp (fun r => a (projIcc 0 T.val T.property r) • u r) 2 (timeMeasure T) := by
  have ha := (a.continuous.comp (continuous_projIcc (h := T.property))).aestronglyMeasurable (μ := timeMeasure T)
  apply hu.of_le_mul (c := ‖a‖) (ha.smul hu.aestronglyMeasurable)
  apply Eventually.of_forall
  intro r
  change ‖a (projIcc 0 T.val T.property r) • u r‖ ≤ ‖a‖*‖u r‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (norm_nonneg _)

theorem time_multiplier_memLp (q : C(TimeInterval T,CellCoeffs))
    (u : ℝ → CellL2) (hu : MemLp u 2 (timeMeasure T)) :
    MemLp (fun r => cellMultiplication (q (projIcc 0 T.val T.property r)) (u r))
      2 (timeMeasure T) := by
  apply time_family_memLp (fun t => cellMultiplication (q t))
    (((cellMultiplication.continuous.comp q.continuous).comp continuous_fst).clm_apply continuous_snd)
    ‖q‖ _ u hu
  intro t z
  exact (cell_product_bound (q t) z).trans
    (mul_le_mul_of_nonneg_right (q.norm_coe_le_norm t) (norm_nonneg z))

theorem time_volterra_memLp (u : ℝ → CellL2) (hu : MemLp u 2 (timeMeasure T)) :
    MemLp (fun r => cellVolterra (u r)) 2 (timeMeasure T) := by
  apply time_family_memLp (fun _ => cellVolterra)
    (cellVolterra.continuous.comp continuous_snd) 1 _ u hu
  intro t z
  simpa only [one_mul] using volterra_bound z

namespace NestedWallFamily
variable (W : NestedWallFamily T)

theorem forward_memLp (u : ℝ → CellL2) (hu : MemLp u 2 (timeMeasure T)) :
    MemLp (fun r => W.forward (projIcc 0 T.val T.property r) (u r)) 2 (timeMeasure T) := by
  apply time_family_memLp W.forward W.forward_joint 1 _ u hu
  intro t z
  simpa only [one_mul] using W.forward_bound t z

theorem reverse_memLp (u : ℝ → CellL2) (hu : MemLp u 2 (timeMeasure T)) :
    MemLp (fun r => W.reverse (projIcc 0 T.val T.property r) (u r)) 2 (timeMeasure T) := by
  apply time_family_memLp W.reverse W.reverse_joint 1 _ u hu
  intro t z
  simpa only [one_mul] using W.reverse_bound t z

noncomputable def forwardRatio : C(TimeInterval T,ℝ) :=
  ⟨fun t => W.motherWidth t/W.childWidth t,
    W.motherWidth.continuous.div W.childWidth.continuous (fun t => (W.child_pos t).ne')⟩

noncomputable def reverseRatio : C(TimeInterval T,ℝ) :=
  ⟨fun t => W.childWidth t/W.motherWidth t,
    W.childWidth.continuous.div W.motherWidth.continuous (fun t => (W.mother_pos t).ne')⟩

/-- The forward transferred second derivative, with the original curvature
and both lower-jet cutoff terms. No change of the actual curvature field. -/
noncomputable def forwardCurvature (q dq ddq : C(TimeInterval T,CellCoeffs))
    (p dp k : ℝ → CellL2) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  (W.forwardRatio t)^2 • W.forward t
    (cellMultiplication (q t) (k r)+(2:ℝ) • cellMultiplication (dq t) (dp r)+
      cellMultiplication (ddq t) (p r))

theorem forwardCurvature_memLp (q dq ddq : C(TimeInterval T,CellCoeffs))
    (p dp k : ℝ → CellL2) (hp : MemLp p 2 (timeMeasure T))
    (hdp : MemLp dp 2 (timeMeasure T)) (hk : MemLp k 2 (timeMeasure T)) :
    MemLp (W.forwardCurvature q dq ddq p dp k) 2 (timeMeasure T) := by
  let t := projIcc 0 T.val T.property
  have h0 := time_multiplier_memLp q k hk
  have h1 : MemLp (fun r => (2:ℝ) • cellMultiplication (dq (t r)) (dp r)) 2 (timeMeasure T) :=
    (time_multiplier_memLp dq dp hdp).const_smul (2:ℝ)
  have h2 := time_multiplier_memLp ddq p hp
  have h : MemLp (fun r => cellMultiplication (q (t r)) (k r)+
      (2:ℝ) • cellMultiplication (dq (t r)) (dp r)+cellMultiplication (ddq (t r)) (p r))
      2 (timeMeasure T) := (h0.add h1).add h2
  have hf := W.forward_memLp _ h
  let a : C(TimeInterval T,ℝ) := ⟨fun t => (W.forwardRatio t)^2,W.forwardRatio.continuous.pow 2⟩
  have hs := time_scalar_memLp a _ hf
  change MemLp (fun r => (W.forwardRatio (t r))^2 • W.forward (t r)
    (cellMultiplication (q (t r)) (k r)+(2:ℝ) • cellMultiplication (dq (t r)) (dp r)+
      cellMultiplication (ddq (t r)) (p r))) 2 (timeMeasure T)
  exact hs

/-- The reverse transferred second derivative for the supported cutoff
branch. Its leading width factor is (dc/dm)², opposite to the forward one. -/
noncomputable def reverseCurvature (q dq ddq : C(TimeInterval T,CellCoeffs))
    (p dp k : ℝ → CellL2) (r : ℝ) : CellL2 :=
  let t := projIcc 0 T.val T.property r
  cellMultiplication (ddq t) (W.reverse t (p r))+
    (2*W.reverseRatio t) • cellMultiplication (dq t) (W.reverse t (dp r))+
    (W.reverseRatio t)^2 • cellMultiplication (q t) (W.reverse t (k r))

theorem reverseCurvature_memLp (q dq ddq : C(TimeInterval T,CellCoeffs))
    (p dp k : ℝ → CellL2) (hp : MemLp p 2 (timeMeasure T))
    (hdp : MemLp dp 2 (timeMeasure T)) (hk : MemLp k 2 (timeMeasure T)) :
    MemLp (W.reverseCurvature q dq ddq p dp k) 2 (timeMeasure T) := by
  have h0 := time_multiplier_memLp ddq _ (W.reverse_memLp p hp)
  have h1 := time_scalar_memLp ((2:ℝ) • W.reverseRatio) _
    (time_multiplier_memLp dq _ (W.reverse_memLp dp hdp))
  have h2 := time_scalar_memLp (W.reverseRatio^2) _
    (time_multiplier_memLp q _ (W.reverse_memLp k hk))
  exact (h0.add h1).add h2

end NestedWallFamily

variable {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

theorem actual_clamped_path_memLp
    (V : ClampedEvolution φ hφ s l d v e M f) :
    MemLp (fun r => V.path (projIcc 0 T.val T.property r)) 2 (timeMeasure T) := by
  exact (time_volterra_memLp _ (time_volterra_memLp _ (Lp.memLp V.curvature))).ae_eq
    (clamped_curvature_double_volterra V)

/-- Both explicit transferred curvature profiles of the actual solution are
strongly measurable and square integrable in time. Spatial-jet qualification
is supplied separately by the forward/reverse cutoff theorems. -/
theorem actual_wall_curvature_profiles_memLp
    (W : NestedWallFamily T) (V : ClampedEvolution φ hφ s l d v e M f)
    (q dq ddq : C(TimeInterval T,CellCoeffs)) :
    let p := fun r => V.path (projIcc 0 T.val T.property r)
    let dp := fun r => cellVolterra (V.curvature r)
    MemLp (W.forwardCurvature q dq ddq p dp V.curvature) 2 (timeMeasure T) ∧
      MemLp (W.reverseCurvature q dq ddq p dp V.curvature) 2 (timeMeasure T) := by
  have hp := actual_clamped_path_memLp V
  have hdp := time_volterra_memLp _ (Lp.memLp V.curvature)
  exact ⟨W.forwardCurvature_memLp q dq ddq _ _ _ hp hdp (Lp.memLp V.curvature),
    W.reverseCurvature_memLp q dq ddq _ _ _ hp hdp (Lp.memLp V.curvature)⟩

end KS.Stability
