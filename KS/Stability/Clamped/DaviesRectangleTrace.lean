import KS.Stability.Clamped.DaviesTimeTrace
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedContinuity

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

theorem davies_rectangle_trace (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ x, (ρ x).im = 0)
    (w χ : ℝ → ℝ) (hw : Continuous w) (hχ : Continuous χ)
    (u v : TimeInterval T) (hu : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v) {l r : ℝ} (hlr : l ≤ r) :
    let a := (s : ℝ)+(u : ℝ)
    let c := (s : ℝ)+(v : ℝ)
    let κ := centeredLinearizedHeightKernel ρ
    let Y := fun t x => χ x*linearizedHeightRegularizedValue φ hφ s T p P κ t x
    let S := fun t x => χ x*(linearizedHeightWeakRHS φ hφ s T P (κ x) (t-s)).re
    (∫ x in l..r, w x*((Y c x)^2/2-(Y a x)^2/2)) =
      ∫ t in a..c, ∫ x in l..r, w x*(Y t x*S t x) := by
  intro a c κ Y S
  let F := fun z : ℝ × ℝ => w z.2*(Y z.1 z.2*S z.1 z.2)
  let rect := Icc a c ×ˢ Icc l r
  have hac : a ≤ c := add_le_add_right huv _
  obtain ⟨hV,hR⟩ := hP.regularized_kernel_joint_continuity φ hφ s T (timeNNReal u) hs hu
    u.property.2 p P ρ hc hr hlr
  have sub : rect ⊆ Icc ((s : ℝ)+(u : ℝ)) ((s : ℝ)+(T : ℝ)) ×ˢ Icc l r :=
    fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans (add_le_add_right v.property.2 _)⟩,hz.2⟩
  have hx := (hχ.comp continuous_snd : Continuous (fun z : ℝ × ℝ => χ z.2)).continuousOn (s := rect)
  have hF : ContinuousOn F rect := (hw.comp continuous_snd).continuousOn.mul
    ((hx.mul (hV.mono sub)).mul (hx.mul (hR.mono sub)))
  have hi : Integrable F ((volume.restrict (Ioc a c)).prod (volume.restrict (Ioc l r))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((boundedMeasurableOnRect_of_continuousOn hac hlr F hF).integrableOn
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  symm
  apply linearizedHeight_rectangle_trace_from_slices hac hlr F _ _ hi
  · filter_upwards [davies_cutoff_time_trace φ hφ s T hs p P hP ρ χ w u v huv] with x hx
    exact hx.2
  · exact .of_forall fun _ _ => rfl

end KS.Stability