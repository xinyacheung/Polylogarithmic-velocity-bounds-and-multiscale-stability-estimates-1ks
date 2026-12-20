import KS.Stability.Clamped.ReverseFixedWeightEnergy
import KS.Stability.Estimates.StrongWeakPairing
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s l d v e M f)
theorem reverse_moving_weighted_graph_integrable (hd : ∀ t,0<d t)
    (q qy qyy : C(TimeInterval T,CellCoeffs)) :
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    let P := fun r => W.agePath (θ r)
    let X := fun r => cellMultiplication (q (θ r)) (P r)
    let Z := fun r => cellMultiplication (q (θ r)) (W.ageCurvature r)+
      (2:ℝ) • cellMultiplication (qy (θ r)) (cellVolterra (W.ageCurvature r))+
        cellMultiplication (qyy (θ r)) (P r)
    Integrable (fun r => ‖X r‖^2) (timeMeasure T) ∧
      Integrable (fun r => (d (timeReverse T (θ r)))⁻¹^4*‖Z r‖^2) (timeMeasure T) := by
  intro θ P X Z
  have hp := reverse_age_path_memLp W
  have hz := Lp.memLp W.ageCurvature
  have hZ : MemLp Z 2 (timeMeasure T) :=
    ((time_multiplier_memLp q _ hz).add ((time_multiplier_memLp qy _ (time_volterra_memLp _ hz)).const_smul (2:ℝ))).add
      (time_multiplier_memLp qyy _ hp)
  let c : C(TimeInterval T,ℝ) := ⟨fun t => (d (timeReverse T t))⁻¹^4,((d.comp (timeReverse T)).continuous.inv₀ (fun t => (hd (timeReverse T t)).ne')).pow 4⟩
  have hc := c.continuous.comp (continuous_projIcc (h := T.property))
  exact ⟨(time_multiplier_memLp q _ hp).norm.integrable_sq,hZ.norm.integrable_sq.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (fun r => c.norm_coe_le_norm (θ r)))⟩
theorem reverse_moving_weighted_weak_trace (hs : 0<s) (hd : ∀ t,0<d t)
    (q : C(TimeInterval T,CellCoeffs)) (z : CellL2) :
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    Continuous (fun r => inner ℝ (cellMultiplication (q (θ r)) (W.agePath (θ r))) z) := by
  intro θ
  obtain ⟨b,c,hc⟩ := reverse_lower_coefficients φ hφ s hs l d hd v e
  obtain ⟨B,_,hB⟩ := (reverse_green_trace φ hφ s l d hd v e M f W b c hc).bounded
  let A := fun r => (cellMultiplication (q (θ r))).adjoint z
  have hA : Continuous A := by
    dsimp [A,θ]
    fun_prop
  have iden (r : ℝ) : inner ℝ (A r) (W.agePath (θ r))=inner ℝ (cellMultiplication (q (θ r)) (W.agePath (θ r))) z := by
    change inner ℝ ((cellMultiplication (q (θ r))).adjoint z) (W.agePath (θ r))=_
    exact (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (real_inner_comm _ _)
  apply continuous_iff_continuousAt.mpr
  intro r
  have wu (p : CellL2) : Continuous (fun r => inner ℝ (W.agePath (θ r)) p) := (W.weakContinuous p).comp continuous_projIcc
  have H := strong_weak_pairing B (hA.tendsto r) (g := fun h => W.agePath (θ h)) (y := W.agePath (θ r))
    (fun p => by simpa only [real_inner_comm p] using (wu p).tendsto r)
    (Eventually.of_forall fun h => hB _)
  rw [iden r] at H
  exact H.congr iden
end KS.Stability