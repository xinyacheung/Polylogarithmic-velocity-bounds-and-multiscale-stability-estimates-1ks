import KS.Stability.Clamped.DaviesRectangleLimit
import KS.Stability.PhysicalSpace.LinearizedHeightCommutatorWindow

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal Topology
namespace KS.Stability

/-- After removing the rectangle, both surviving zeroth-order spacetime
densities are integrable; the drift error represents the actual convolution. -/
theorem davies_bulk_limits (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (u v : TimeInterval T)
    (hu : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v) (w : ℝ → ℝ) (hw : Measurable w) (hb : ∀ x, |w x| ≤ 1) :
    let a := (s : ℝ)+(u : ℝ)
    let c := (s : ℝ)+(v : ℝ)
    let μ := (volume.restrict (Ioc a c)).prod (volume : Measure ℝ)
    let τ := fun t => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let rectIntegral := fun (n : ℕ) (g : ℝ × ℝ → ℝ) => let R := (n : ℝ)+1
      ∫ t in a..c, ∫ x in -(3*R)..3*R, (physicalLinearizedHeightCutoff R x)^2*g (t,x)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ρ : Schwartz) (ε : ℝ),
      HasCompactSupport (ρ : ℝ → ℂ) → (∀ x, (ρ x).im = 0) →
      (∀ x, 0 ≤ (ρ x).re) → (∫ x, (ρ x).re) = 1 → (∀ x, ε < |x| → (ρ x).re = 0) →
      let V := fun q : ℝ × ℝ => linearizedHeightRegularizedValue φ hφ s T p P
        (centeredLinearizedHeightKernel ρ) ((s : ℝ)+(τ q.1 : ℝ)) q.2
      ∃ C : ℝ × ℝ → ℝ, Continuous C ∧ (∀ t ∈ Icc a c, ∀ x, C (t,x) = centeredLinearizedHeightDriftError ρ
          (physicalKSHeightSlope φ hφ t) (fun y => (h1D1 (P (τ t)) y).re) x) ∧
        Integrable (fun q => (C q)^2) μ ∧ (∫ q, (C q)^2 ∂μ) ≤ B*ε^2 ∧
        ∀ g ∈ ({fun q : ℝ × ℝ => w q.2*(V q)^2, fun q : ℝ × ℝ => w q.2*(V q*C q)} : Set _),
          Integrable g μ ∧ Tendsto (fun n => rectIntegral n g) atTop (𝓝 (∫ q, g q ∂μ)) := by
  intro a c μ τ rectIntegral
  obtain ⟨B,hB,H⟩ := hP.centered_kernel_commutator_window φ hφ s T p P u v hu huv
  refine ⟨B,hB,?_⟩
  intro ρ ε hc hr hp hm hε V
  obtain ⟨C,hC,he,hCs,hCb⟩ := H ρ ε hc hp hm hε
  refine ⟨C,hC,he,hCs,hCb,?_⟩
  have hVs : Integrable (fun q => (V q)^2) μ := by
    simpa only [iteratedDeriv_zero] using hP.regularized_jet_window_sq_integrable φ hφ s T p P ρ hc hr 0 a c
  have hVc : Continuous V := by
    simpa only [iteratedDeriv_zero] using hP.regularized_jet_joint_continuous φ hφ s T p P ρ hc 0
  have hv := (memLp_two_iff_integrable_sq hVc.aestronglyMeasurable).mpr hVs
  have hd := (memLp_two_iff_integrable_sq hC.aestronglyMeasurable).mpr hCs
  have hmul := memLp_one_iff_integrable.mp (hv.fun_mul hd)
  have weight (g : ℝ × ℝ → ℝ) (h : Integrable g μ) : Integrable (fun q => w q.2*g q) μ :=
    h.bdd_mul (hw.comp measurable_snd).aestronglyMeasurable (.of_forall fun q => hb q.2)
  intro g hg
  have hi : Integrable g μ := by
    rcases hg with h | h
    · exact h ▸ weight _ hVs
    · rw [Set.mem_singleton_iff] at h
      rw [h]; exact weight _ hmul
  exact ⟨hi,(davies_rectangle_limit (add_le_add_right huv _) g hi).2⟩

end KS.Stability