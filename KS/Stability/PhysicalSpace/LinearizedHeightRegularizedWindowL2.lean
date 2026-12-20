import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedContinuity
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedL2

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Convolution BoundedContinuousFunction Topology

namespace KS.Stability

/-- All fixed-kernel spatial jets of the actual regularized primitive
have a jointly continuous, clamped-in-time representative. -/
theorem IsPhysicalLinearizedHeight.regularized_jet_joint_continuous
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (n : ℕ) :
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ)
    Continuous (fun p : ℝ × ℝ =>
      iteratedDeriv n (V ((s : ℝ) + (Set.projIcc 0 (T : ℝ) T.property (p.1-s) : ℝ))) p.2) := by
  dsimp only
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let F : ℝ × ℝ → ℂ := fun p => h1Representative (P (u p.1)) p.2
  let D := schwartzDerivative n ρ
  have hu : Continuous u := continuous_projIcc.comp (continuous_id.sub continuous_const)
  have hF : Continuous F :=
    (h1Representative.continuous.comp (P.continuous.comp (hu.comp continuous_fst))).eval continuous_snd
  have hcD : HasCompactSupport (D : ℝ → ℂ) := by
    change HasCompactSupport (fun y => D y)
    simp_rw [D, schwartzDerivative_coe]
    induction n with
    | zero => exact hcρ
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  let H : ℝ × ℝ → ℂ := fun p => ∫ y, D (p.2-y) * F (p.1,y)
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro p
    have hlr : p.2-1 ≤ p.2+1 := by linarith
    have hb := continuousOn_centered_integral_on_band F hF D D.continuous hcD hlr
    have hm : (univ : Set ℝ) ×ˢ Icc (p.2-1) (p.2+1) ∈ 𝓝 p := by
      exact prod_mem_nhds univ_mem (Icc_mem_nhds (by linarith) (by linarith))
    exact hb.continuousAt hm
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ)
  have he : (fun p : ℝ × ℝ => iteratedDeriv n (V ((s : ℝ) + (u p.1 : ℝ))) p.2) =
      fun p => (H p).re := by
    funext p
    let f := h1Representative (P (u p.1))
    let L := ContinuousLinearMap.mul ℝ ℂ
    have hfl : LocallyIntegrable (f : ℝ → ℂ) volume := f.continuous.locallyIntegrable
    have hj := congrArg (iteratedDeriv n) (hP.regularizedValue_eq_convolution φ₀ hφ s T P₀ P ρ (u p.1))
    change iteratedDeriv n (V ((s : ℝ) + (u p.1 : ℝ))) p.2 = _
    refine (congrFun hj p.2).trans ?_
    have hc : ContDiff ℝ (⊤ : ℕ∞) ((f : ℝ → ℂ) ⋆[L, volume] (ρ : ℝ → ℂ)) :=
      hcρ.contDiff_convolution_right L hfl (ρ.smooth ⊤)
    change iteratedDeriv n (fun x => ((f : ℝ → ℂ) ⋆[L, volume] (ρ : ℝ → ℂ)) x |>.re) p.2 = _
    rw [iteratedDeriv_real_part _ hc, iteratedDeriv_compact_convolution_right _ _ hfl (ρ.smooth ⊤) hcρ]
    apply congrArg Complex.re
    change (∫ y, f y * iteratedDeriv n (ρ : ℝ → ℂ) (p.2-y)) = _
    apply integral_congr_ae
    filter_upwards with y
    change _ = D (p.2-y) * f y
    rw [show D (p.2-y) = iteratedDeriv n (ρ : ℝ → ℂ) (p.2-y) from
      congrFun (schwartzDerivative_coe n ρ) (p.2-y), mul_comm]
  change Continuous (fun p : ℝ × ℝ => iteratedDeriv n (V ((s : ℝ) + (u p.1 : ℝ))) p.2)
  rw [he]
  exact Complex.continuous_re.comp hH

/-- Uniform fixed-kernel slice bounds give true spacetime square
integrability under Lebesgue measure on any subwindow and the full line. -/
theorem IsPhysicalLinearizedHeight.regularized_jet_window_sq_integrable
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (n : ℕ) (a c : ℝ) :
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ)
    let J := fun p : ℝ × ℝ =>
      iteratedDeriv n (V ((s : ℝ) + (Set.projIcc 0 (T : ℝ) T.property (p.1-s) : ℝ))) p.2
    Integrable (fun p => (J p)^2)
      ((volume.restrict (Ioc a c)).prod (volume : Measure ℝ)) := by
  dsimp only
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let ν : Measure ℝ := volume.restrict (Ioc a c)
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ)
  let G := fun p : ℝ × ℝ => (iteratedDeriv n (V ((s : ℝ) + (u p.1 : ℝ))) p.2)^2
  have hG : Continuous G :=
    (hP.regularized_jet_joint_continuous φ₀ hφ s T P₀ P ρ hcρ n).pow 2
  obtain ⟨B,hB,hJ⟩ := hP.regularized_jet_sq_integral φ₀ hφ s T P₀ P ρ hcρ hρ n
  change Integrable G (ν.prod volume)
  apply (integrable_prod_iff hG.measurable.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun t => (hJ (u t)).1, ?_⟩
  have hbound (t : ℝ) : (∫ x, ‖G (t,x)‖) ≤ B*‖h1ToL2‖^2*‖P‖^2 := by
    simp_rw [G, Real.norm_of_nonneg (sq_nonneg _)]
    refine (hJ (u t)).2.trans ?_
    have h := h1ToL2.le_opNorm (P (u t))
    have h' : ‖h1ToL2 (P (u t))‖ ≤ ‖h1ToL2‖*‖P‖ :=
      h.trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm P (u t)) (norm_nonneg _))
    simpa only [mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h' 2) hB
  apply (integrable_const (B*‖h1ToL2‖^2*‖P‖^2)).mono'
    ((hG.norm.measurable.aestronglyMeasurable (μ := ν.prod (volume : Measure ℝ))).integral_prod_right')
  exact Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbound t


end KS.Stability
