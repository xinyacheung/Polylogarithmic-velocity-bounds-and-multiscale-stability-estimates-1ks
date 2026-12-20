import KS.Stability.PhysicalSpace.LinearizedHeightCenteredContinuity

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

/-- The linear KS test is the same kernel differentiated before centering. -/
theorem schwartzLinear_centeredLinearizedHeightKernel_eq (ρ : Schwartz) (x : ℝ) :
    schwartzLinear 0 (centeredLinearizedHeightKernel ρ x) =
      centeredLinearizedHeightKernel (schwartzLinear 0 ρ) x := by
  ext y
  rw [schwartzLinear_centeredLinearizedHeightKernel_apply,
    centeredLinearizedHeightKernel_apply, schwartzLinear_apply]
  push_cast
  ring

theorem hasCompactSupport_schwartzLinear_zero (ρ : Schwartz)
    (hρ : HasCompactSupport (ρ : ℝ → ℂ)) :
    HasCompactSupport (schwartzLinear 0 ρ : ℝ → ℂ) := by
  have he : (schwartzLinear 0 ρ : ℝ → ℂ) =
      fun x => -(iteratedDeriv 2 (ρ : ℝ → ℂ) x) - iteratedDeriv 4 (ρ : ℝ → ℂ) x := by
    funext x
    rw [schwartzLinear_apply]
    push_cast
    ring
  rw [he]
  have hi (n : ℕ) : HasCompactSupport (iteratedDeriv n (ρ : ℝ → ℂ)) := by
    induction n with
    | zero => exact hρ
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  exact (hi 2).neg.sub (hi 4)

set_option maxHeartbeats 650000 in
/-- The genuine regularized height and genuine weak generator are jointly
continuous on compact spatial bands of a closed positive elapsed tail.
The weak drift is evaluated with the same H² slope lift, not a new function. -/
theorem IsPhysicalLinearizedHeight.regularized_kernel_joint_continuity
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0)
    (hs : 0 < s) (hδ : 0 < δ) (hδT : δ ≤ T)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    {l r : ℝ} (hlr : l ≤ r) :
    let a := (s : ℝ) + (δ : ℝ)
    let c := (s : ℝ) + (T : ℝ)
    let D := Icc a c ×ˢ Icc l r
    ContinuousOn (fun p : ℝ × ℝ => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ) p.1 p.2) D ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      (linearizedHeightWeakRHS φ₀ hφ s T P (centeredLinearizedHeightKernel ρ p.2) (p.1-s)).re) D := by
  dsimp only
  let a := (s : ℝ) + (δ : ℝ)
  let c := (s : ℝ) + (T : ℝ)
  let D := Icc a c ×ˢ Icc l r
  let u := fun t : ℝ => Set.projIcc (δ : ℝ) (T : ℝ) hδT (t-s)
  let h0 := fun t => includeTimeIntervalFrom δ T (u t)
  let F : ℝ × ℝ → ℂ := fun p => h1Representative (P (h0 p.1)) p.2
  obtain ⟨Z, hZ⟩ := hP.exists_H2_tail φ₀ hφ s T δ hδ P₀ P
  let z : ℝ × ℝ → ℝ := fun p => (h2Representative0 (Z (u p.1)) p.2).re
  let U := physicalKSHeightSlope φ₀ hφ
  let B : ℝ × ℝ → ℝ := fun p => U ((s : ℝ) + (u p.1 : ℝ)) p.2
  let ρR : ℝ → ℝ := fun y => (ρ y).re
  have hu : Continuous u := continuous_projIcc.comp (continuous_id.sub continuous_const)
  have hh0 : Continuous h0 := (includeTimeIntervalFrom δ T).continuous.comp hu
  have hF : Continuous F :=
    (h1Representative.continuous.comp (P.continuous.comp (hh0.comp continuous_fst))).eval continuous_snd
  have hz : Continuous z := Complex.continuous_re.comp
    ((h2Representative0.continuous.comp (Z.continuous.comp (hu.comp continuous_fst))).eval continuous_snd)
  have hU : ContinuousOn (Function.uncurry U) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ₀ hφ 1 (by norm_num)))
  have hb : Continuous B := by
    let C : ℝ × ℝ → ℝ × ℝ := fun p => ((s : ℝ) + (u p.1 : ℝ), p.2)
    have hC : Continuous C := (continuous_const.add
      (continuous_subtype_val.comp (hu.comp continuous_fst))).prodMk continuous_snd
    have hmap (p : ℝ × ℝ) : C p ∈ Ioi (0 : ℝ) ×ˢ univ := by
      have hs' : 0 < (s : ℝ) := hs
      have hnon : 0 ≤ (u p.1 : ℝ) := δ.property.trans (u p.1).property.1
      exact ⟨add_pos_of_pos_of_nonneg hs' hnon, mem_univ _⟩
    change Continuous (Function.uncurry U ∘ C)
    exact hU.comp_continuous hC hmap
  have hsR : HasCompactSupport ρR := by
    obtain ⟨K, hK, hρK⟩ := exists_compact_iff_hasCompactSupport.mpr hc
    exact exists_compact_iff_hasCompactSupport.mp ⟨K, hK, fun x hx => by
      change (ρ x).re = 0
      rw [hρK x hx, Complex.zero_re]⟩
  have hR : Continuous ρR := Complex.continuous_re.comp ρ.continuous
  have hEq (p : ℝ × ℝ) (hp : p ∈ D) : (s : ℝ) + (u p.1 : ℝ) = p.1 := by
    have hm : p.1 - (s : ℝ) ∈ Icc (δ : ℝ) (T : ℝ) := by
      exact ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩
    have he : (u p.1 : ℝ) = p.1 - (s : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem (a := (δ : ℝ)) (b := (T : ℝ)) hδT hm)
    rw [he, add_sub_cancel]
  have hEq' (p : ℝ × ℝ) (hp : p ∈ D) : (h0 p.1 : ℝ) = p.1-(s : ℝ) := by
    change (u p.1 : ℝ) = p.1-(s : ℝ)
    linarith only [hEq p hp]
  have hBand : D ⊆ (univ : Set ℝ) ×ˢ Icc l r := fun _ h => ⟨mem_univ _, h.2⟩
  have hcont0 := (continuousOn_centered_integral_on_band F hF (ρ : ℝ → ℂ) ρ.continuous hc hlr).mono hBand
  have hcontL := (continuousOn_centered_integral_on_band F hF (schwartzLinear 0 ρ : ℝ → ℂ)
    (schwartzLinear 0 ρ).continuous (hasCompactSupport_schwartzLinear_zero ρ hc) hlr).mono hBand
  have hcontD := (continuousOn_centered_integral_on_band (fun p => B p * z p)
    (hb.mul hz) ρR hR hsR hlr).mono hBand
  constructor
  · apply (Complex.continuous_re.comp_continuousOn hcont0).congr
    intro p hp
    have h := hP.regularizedValue_eq_convolution φ₀ hφ s T P₀ P ρ (h0 p.1)
    have htime : (s : ℝ) + (h0 p.1 : ℝ) = p.1 := hEq p hp
    have hx := congrFun h p.2
    rw [htime] at hx
    refine hx.trans (congrArg Complex.re ?_)
    apply integral_congr_ae
    filter_upwards with y
    change F (p.1,y) * ρ (p.2-y) = ρ (p.2-y) * F (p.1,y)
    ring
  · apply ((Complex.continuous_re.comp_continuousOn hcontL).sub hcontD).congr
    intro p hp
    let t := h0 p.1
    let κ := centeredLinearizedHeightKernel ρ p.2
    let 𝒟 := fun y => (ρ (p.2-y)).re *
      (physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (t : ℝ)) y * ((h1D1 (P t)) y).re)
    have hRHS := linearizedHeightWeakRHS_at φ₀ hφ s T P κ t
    change (linearizedHeightWeakRHS φ₀ hφ s T P κ (p.1-s)).re = _
    rw [← hEq' p hp]
    have heD := real_centeredHeightDrift_eq_physical φ₀ hφ s T hs P ρ hρ t p.2
    change (schwartzTestL1 κ
      (productL1 (h1D1 (globalHeight φ₀ hφ (s + timeNNReal t))) (h1D1 (P t)) +
       productL1 (h1D1 (P t)) (h1D1 (globalHeight φ₀ hφ (s + timeNNReal t))))).re = _ at heD
    rw [hRHS, Complex.sub_re, heD]
    congr 1
    · rw [schwartzLinear_centeredLinearizedHeightKernel_eq, schwartzTestL2_apply]
      apply congrArg Complex.re
      apply integral_congr_ae
      filter_upwards [h1Representative_ae (P t)] with y hy
      rw [centeredLinearizedHeightKernel_apply, ← hy]
    · apply integral_congr_ae
      filter_upwards [h2Representative0_ae (Z (u p.1))] with y hy
      have hh := hy.trans (congrArg (fun z : L2 => z y) (hZ (u p.1)))
      change (ρ (p.2-y)).re *
        (physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (t : ℝ)) y * ((h1D1 (P t)) y).re) =
        (ρ (p.2-y)).re * (B (p.1,y) * z (p.1,y))

      rw [← hh]
      rfl


end KS.Stability
