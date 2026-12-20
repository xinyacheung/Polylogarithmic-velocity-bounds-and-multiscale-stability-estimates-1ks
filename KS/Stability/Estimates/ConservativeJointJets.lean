import KS.Stability.Estimates.ConservativeRegularizedPDE

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BoundedContinuousFunction
namespace KS.Stability

/-- Continuity of every smoothed spatial derivative on the same closed
positive tail. A continuous representative on that tail suffices. -/
theorem joint_convolution_jet (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ))
    (n : ℕ) (I : Set ℝ) (F : ℝ → ℝ → ℂ) (G : ℝ × ℝ → ℂ) (hG : Continuous G)
    (he : ∀ t ∈ I, F t =ᵐ[volume] fun y => G (t,y)) {l r : ℝ} (hlr : l ≤ r) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (conservative_convolution (F p.1) ρ) p.2)
      (I ×ˢ Icc l r) := by
  have hh (n : ℕ) : HasCompactSupport (schwartzDerivative n ρ : ℝ → ℂ) := by
    rw [schwartzDerivative_coe]
    induction n with
    | zero => exact hc
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have H := continuousOn_centered_integral_on_band G hG _ (schwartzDerivative n ρ).continuous (hh n) hlr
  apply (Complex.continuous_re.comp_continuousOn (H.mono (prod_mono (subset_univ _) Subset.rfl))).congr
  intro p hp
  have hloc : LocallyIntegrable (F p.1) volume :=
    (locallyIntegrable_congr (he p.1 hp.1)).mpr ((hG.comp (continuous_const.prodMk continuous_id)).locallyIntegrable)
  change iteratedDeriv n (conservative_convolution (F p.1) ρ) p.2 = _
  rw [conservative_convolution_jet _ hloc ρ hc]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [he p.1 hp.1] with y hy
  rw [hy,mul_comm]

/- Joint representatives and all smoothed jets of the actual slope and
of the physical flux U z on a positive elapsed time band. -/
theorem conservative_jets_of_lift (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T δ : ℝ≥0) (hs : 0 < s) (hδT : δ ≤ T) (z : Trajectory T)
    (Z : C(Icc δ.val T.val, H2)) (hZ : ∀ t, h2ToL2 (Z t) = z (includeTimeIntervalFrom δ T t))
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) {l r : ℝ} (hlr : l ≤ r) :
    let τ := projIcc 0 T.val T.property
    let Y := fun v => conservative_convolution (z (τ v)) ρ
    let F := fun v => conservative_convolution
      (fun y => (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ v).val) y : ℂ)*z (τ v) y) ρ
    ∀ n : ℕ, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (Y p.1) p.2) (Icc δ.val T.val ×ˢ Icc l r) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (F p.1) p.2) (Icc δ.val T.val ×ˢ Icc l r) := by
  intro τ Y F n
  let S := projIcc δ.val T.val hδT
  let G := fun p : ℝ × ℝ => h2Representative0 (Z (S p.1)) p.2
  have hS : Continuous S := continuous_projIcc
  have hτ : Continuous τ := continuous_projIcc
  have hG : Continuous G := ((h2Representative0.continuous.comp
    (Z.continuous.comp (hS.comp continuous_fst))).eval continuous_snd)
  have he (t : ℝ) (ht : t ∈ Icc δ.val T.val) : (z (τ t) : ℝ → ℂ) =ᵐ[volume] fun y => G (t,y) := by
    have hu : includeTimeIntervalFrom δ T (S t) = τ t := by
      exact Subtype.ext ((congrArg Subtype.val (projIcc_of_mem (a := δ.val) (b := T.val) hδT ht)).trans
        (congrArg Subtype.val (projIcc_of_mem (a := (0 : ℝ)) (b := T.val) T.property ⟨δ.property.trans ht.1,ht.2⟩)).symm)
    have hh := h2Representative0_ae (Z (S t))
    have eqL : h2ToL2 (Z (S t)) = z (τ t) := (hZ (S t)).trans (congrArg z hu)
    rw [← eqL]
    exact hh.symm
  let B := fun p : ℝ × ℝ => physicalKSHeightSlope φ hφ ((s : ℝ)+(τ p.1).val) p.2
  have hU : ContinuousOn (Function.uncurry (physicalKSHeightSlope φ hφ)) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 1 (by norm_num)))
  have hB : Continuous B := by
    let C : ℝ × ℝ → ℝ × ℝ := fun p => ((s : ℝ) + (τ p.1 : ℝ), p.2)
    have hC : Continuous C := (continuous_const.add
      (continuous_subtype_val.comp (hτ.comp continuous_fst))).prodMk continuous_snd
    have hmap (p : ℝ × ℝ) : C p ∈ Ioi (0 : ℝ) ×ˢ univ :=
      ⟨add_pos_of_pos_of_nonneg (show (0:ℝ) < s from hs) (τ p.1).property.1,mem_univ _⟩
    change Continuous (Function.uncurry (physicalKSHeightSlope φ hφ) ∘ C)
    exact hU.comp_continuous hC hmap
  refine ⟨joint_convolution_jet ρ hc n (Icc δ.val T.val) (fun v => (z (τ v) : ℝ → ℂ)) G hG he hlr,?_⟩
  refine joint_convolution_jet ρ hc n (Icc δ.val T.val) (fun v y => (B (v,y) : ℂ)*z (τ v) y) (fun p => (B p : ℂ)*G p) ((Complex.continuous_ofReal.comp hB).mul hG) ?_ hlr
  intro t ht
  filter_upwards [he t ht] with y hy using congrArg (fun c : ℂ => (B (t,y) : ℂ)*c) hy

set_option maxHeartbeats 180000 in
theorem actual_conservative_jets (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T δ : ℝ≥0) (hs : 0 < s) (hδ : 0 < δ) (hδT : δ ≤ T) (f : realL2Space)
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) {l r : ℝ} (hlr : l ≤ r) :
    let z := slopeU φ hφ s T f
    let τ := projIcc 0 T.val T.property
    let Y := fun v => conservative_convolution (z (τ v)) ρ
    let F := fun v => conservative_convolution
      (fun y => (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ v).val) y : ℂ)*z (τ v) y) ρ
    ∀ n : ℕ, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (Y p.1) p.2) (Icc δ.val T.val ×ˢ Icc l r) ∧
      ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (F p.1) p.2) (Icc δ.val T.val ×ˢ Icc l r) := by
  intro z τ Y F n
  let u := shiftedKSHeightSlope φ hφ s T
  have hz : z = slopeMap T u f.val z := (((conservative_operator φ hφ s T).choose_spec f).2 z).mpr rfl
  obtain ⟨Z,hZ⟩ := linearizedSlope_mild_exists_H2_tail T δ hδ u z f.val hz
  exact conservative_jets_of_lift φ hφ s T δ hs hδT z Z hZ ρ hc hlr n

end KS.Stability