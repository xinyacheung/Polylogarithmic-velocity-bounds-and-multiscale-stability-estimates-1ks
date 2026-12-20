import KS.Stability.Clamped.CurvatureSlicesTime

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
local instance : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure]⟩

/-- A fixed C² spatial test has the actual curvature identity at almost every
time. Spatial endpoint traces of the test remain unrestricted. -/
theorem clamped_curvature_slice_test
    (W : ClampedEvolution φ hφ s l d v e M f)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (x y : CellL2)
    (hx : (x : ℝ → ℝ) =ᵐ[cellMeasure] g)
    (hy : (y : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g) :
    ∀ᵐ r ∂timeMeasure T, inner ℝ (W.curvature r) x =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) y := by
  have hleft : Integrable (fun r => inner ℝ (W.curvature r) x) (timeMeasure T) :=
    (MemLp.integrable (by norm_num : (1:ENNReal) ≤ 2) (Lp.memLp W.curvature)).inner_const x
  have hright : Integrable (fun r => inner ℝ (W.path (projIcc 0 T.val T.property r)) y)
      (timeMeasure T) :=
    ((W.weakContinuous y).comp continuous_projIcc).integrableOn_Ioc
  apply ae_eq_of_integral_contDiff_smul_eq hleft.locallyIntegrable hright.locallyIntegrable
  intro a ha _
  let A : C(TimeInterval T,ℝ) := ⟨fun t => a t.val,ha.continuous.comp continuous_subtype_val⟩
  have H := clamped_curvature_time_test W g hg x y hx hy A
  have hA : ∀ᵐ r ∂timeMeasure T,A (projIcc 0 T.val T.property r)=a r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))] with r hr
    simp only [A,ContinuousMap.coe_mk,projIcc_of_mem T.property ⟨hr.1.le,hr.2⟩]
  calc
    _ = ∫ r,A (projIcc 0 T.val T.property r)*inner ℝ (W.curvature r) x ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [hA] with r hr
      simp only [hr,smul_eq_mul]
    _ = _ := H
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hA] with r hr
      simp only [hr,smul_eq_mul]

end KS.Stability
