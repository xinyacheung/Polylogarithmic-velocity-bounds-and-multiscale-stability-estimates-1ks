import KS.Stability.PhysicalSpace.LinearizedHeightJetDisplacement

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

private theorem sq_integral_on_window_of_slices (a c B : ℝ)
    (G : ℝ × ℝ → ℝ) (hm : Measurable G)
    (hs : ∀ t, Integrable (fun x => (G (t,x))^2) volume ∧
      (∫ x, (G (t,x))^2) ≤ B) :
    let ν : Measure ℝ := volume.restrict (Ioc a c)
    let μ : Measure (ℝ × ℝ) := ν.prod volume
    Integrable (fun p => (G p)^2) μ ∧ ∫ p, (G p)^2 ∂μ ≤ ν.real univ*B := by
  dsimp only
  let ν : Measure ℝ := volume.restrict (Ioc a c)
  let μ : Measure (ℝ × ℝ) := ν.prod volume
  let F := fun p => (G p)^2
  have hmF : Measurable F := hm.pow_const 2
  have hI : Integrable F μ := by
    apply (integrable_prod_iff hmF.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (hs t).1,?_⟩
    have hc : AEStronglyMeasurable (fun t => ∫ x, ‖F (t,x)‖) ν :=
      hmF.norm.aestronglyMeasurable.integral_prod_right'
    apply (integrable_const B).mono' hc
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hh : (∫ x, ‖F (t,x)‖) = ∫ x, (G (t,x))^2 :=
      integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (sq_nonneg _))
    rw [hh]
    exact (hs t).2
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI]
  exact (integral_mono hI.integral_prod_left (integrable_const B) (fun t => (hs t).2)).trans_eq (by rw [integral_const,smul_eq_mul])

set_option maxHeartbeats 850000 in
/-- The true jet on a positive elapsed slab has jointly continuous
representatives. The actual probability-kernel regularizations
converge to those same representatives in spacetime L². -/
theorem IsPhysicalLinearizedHeight.actual_three_jets_window_L2
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (a c : ℝ) :
    let I := Icc (δ : ℝ) (T : ℝ)
    let ν : Measure ℝ := volume.restrict (Ioc a c)
    let μ : Measure (ℝ × ℝ) := ν.prod volume
    let u := fun t : ℝ => Set.projIcc (δ : ℝ) (T : ℝ) hδT (t-s)
    ∃ (F : Fin 3 → C(I,L2)) (G : Fin 3 → ℝ × ℝ → ℝ),
      (∀ j, Continuous (G j) ∧ Integrable (fun p => (G j p)^2) μ) ∧
      (∀ j t, (fun x => G j (t,x)) =ᵐ[volume] fun x => (F j (u t) x).re) ∧
      (∀ t, F 0 t = h1ToL2 (P (includeTimeIntervalFrom δ T t))) ∧
      (∀ t, F 1 t = h1D1 (P (includeTimeIntervalFrom δ T t))) ∧
      (∀ t, (F 2 t : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (F 1 t : 𝓢'(ℝ, ℂ))) ∧
      ∀ η : ℝ, 0 < η → ∃ r > 0, ∀ (ρ : Schwartz) (ε : ℝ), ε < r →
        HasCompactSupport (ρ : ℝ → ℂ) → (∀ x, 0 ≤ (ρ x).re) → (∀ x, (ρ x).im = 0) →
        (∫ x, (ρ x).re) = 1 → (∀ x, ε < |x| → (ρ x).re = 0) → ∀ (j : Fin 3),
        let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
        let D := fun p : ℝ × ℝ => iteratedDeriv (j : ℕ) (V ((s : ℝ)+(u p.1 : ℝ))) p.2 - G j p
        Integrable (fun p => (D p)^2) μ ∧ ∫ p, (D p)^2 ∂μ ≤ ν.real univ*η^2 := by
  dsimp only
  let ν : Measure ℝ := volume.restrict (Ioc a c)
  let μ : Measure (ℝ × ℝ) := ν.prod volume
  let u := fun t : ℝ => Set.projIcc (δ : ℝ) (T : ℝ) hδT (t-s)
  let w := fun t => includeTimeIntervalFrom δ T (u t)
  obtain ⟨Z,F,hZ,hF₂,hF₀,hF₁,hFderiv,hF⟩ :=
    hP.three_regularized_jets_small φ₀ hφ s T δ hδ P₀ P
  let G₀ : ℝ × ℝ → ℝ := fun p => (h1Representative (P (w p.1)) p.2).re
  let G₁ : ℝ × ℝ → ℝ := fun p => (h2Representative0 (Z (u p.1)) p.2).re
  let G₂ : ℝ × ℝ → ℝ := fun p => (h2Representative1 (Z (u p.1)) p.2).re
  let G : Fin 3 → ℝ × ℝ → ℝ := ![G₀,G₁,G₂]
  have hu : Continuous u := continuous_projIcc.comp (continuous_id.sub continuous_const)
  have hw : Continuous w := (includeTimeIntervalFrom δ T).continuous.comp hu
  have hG₀ : Continuous G₀ := Complex.continuous_re.comp
    ((h1Representative.continuous.comp (P.continuous.comp (hw.comp continuous_fst))).eval continuous_snd)
  have hG₁ : Continuous G₁ := Complex.continuous_re.comp
    ((h2Representative0.continuous.comp (Z.continuous.comp (hu.comp continuous_fst))).eval continuous_snd)
  have hG₂ : Continuous G₂ := Complex.continuous_re.comp
    ((h2Representative1.continuous.comp (Z.continuous.comp (hu.comp continuous_fst))).eval continuous_snd)
  have hG (j : Fin 3) : Continuous (G j) := by
    fin_cases j
    · exact hG₀
    · exact hG₁
    · exact hG₂
  have hmatch (j : Fin 3) (t : ℝ) :
      (fun x => G j (t,x)) =ᵐ[volume] fun x => (F j (u t) x).re := by
    fin_cases j
    · change (fun x => G₀ (t,x)) =ᵐ[volume] fun x => (F 0 (u t) x).re
      rw [hF₀ (u t)]
      exact (h1Representative_ae (P (w t))).mono fun _ hx => congrArg Complex.re hx
    · change (fun x => G₁ (t,x)) =ᵐ[volume] fun x => (F 1 (u t) x).re
      rw [hF₁ (u t), ← hZ (u t)]
      exact (h2Representative0_ae (Z (u t))).mono fun _ hx => congrArg Complex.re hx
    · change (fun x => G₂ (t,x)) =ᵐ[volume] fun x => (F 2 (u t) x).re
      rw [hF₂ (u t)]
      exact (h2Representative1_ae (Z (u t))).mono fun _ hx => congrArg Complex.re hx
  refine ⟨F,G,?_,hmatch,hF₀,hF₁,hFderiv,?_⟩
  · intro j
    refine ⟨hG j,?_⟩
    have hslice (t : ℝ) : Integrable (fun x => (G j (t,x))^2) volume ∧
        (∫ x, (G j (t,x))^2) ≤ ‖F j‖^2 := by
      let g := F j (u t)
      have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
      have hb : ∀ᵐ x ∂volume, (G j (t,x))^2 ≤ ‖g x‖^2 := by
        filter_upwards [hmatch j t] with x hx
        rw [hx,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      have hgm : Measurable (fun x => (G j (t,x))^2) :=
        (((hG j).comp (continuous_const.prodMk continuous_id)).pow 2).measurable
      have hI := hi.mono' hgm.aestronglyMeasurable (hb.mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hx)
      refine ⟨hI,(integral_mono_ae hI hi hb).trans ?_⟩
      rw [← l2_norm_sq_eq_integral g]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (F j) (u t)) 2
    exact (sq_integral_on_window_of_slices a c _ (G j) (hG j).measurable hslice).1
  · intro η hη
    obtain ⟨r,hr,hε⟩ := hF η hη
    refine ⟨r,hr,?_⟩
    intro ρ ε hεr hc hp hi hm hs j
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let D : ℝ × ℝ → ℝ := fun p => iteratedDeriv (j : ℕ) (V ((s : ℝ)+(u p.1 : ℝ))) p.2 - G j p
    have hJ : Continuous (fun p : ℝ × ℝ => iteratedDeriv (j : ℕ)
        (V ((s : ℝ)+(u p.1 : ℝ))) p.2) := by
      let f := fun p : ℝ × ℝ => ((s : ℝ)+(u p.1 : ℝ),p.2)
      have hf : Continuous f := (continuous_const.add
        (continuous_subtype_val.comp (hu.comp continuous_fst))).prodMk continuous_snd
      apply ((hP.regularized_jet_joint_continuous φ₀ hφ s T P₀ P ρ hc (j : ℕ)).comp hf).congr
      intro p
      have hmem : (u p.1 : ℝ) ∈ Icc 0 (T : ℝ) :=
        ⟨δ.property.trans (u p.1).property.1,(u p.1).property.2⟩
      have he : (Set.projIcc 0 (T : ℝ) T.property ((s : ℝ)+(u p.1 : ℝ)-s) : ℝ) =
          (u p.1 : ℝ) := by
        rw [add_sub_cancel_left]
        exact congrArg Subtype.val
          (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hmem)
      change iteratedDeriv (j : ℕ)
        (V ((s : ℝ)+(Set.projIcc 0 (T : ℝ) T.property ((s : ℝ)+(u p.1 : ℝ)-s) : ℝ))) p.2 = _
      rw [he]
    have hD : Continuous D := hJ.sub (hG j)
    have hslice (t : ℝ) : Integrable (fun x => (D (t,x))^2) volume ∧
        (∫ x, (D (t,x))^2) ≤ η^2 := by
      obtain ⟨hi',hb⟩ := hε ρ ε hεr hc hp hi hm hs (u t) j
      have heq : (fun x => (iteratedDeriv (j : ℕ) (V ((s : ℝ)+(u t : ℝ))) x -
        (F j (u t) x).re)^2) =ᵐ[volume] fun x => (D (t,x))^2 := by
        filter_upwards [hmatch j t] with x hx
        dsimp only [D]
        rw [hx]
      exact ⟨hi'.congr heq, (integral_congr_ae heq).symm.le.trans hb⟩
    exact sq_integral_on_window_of_slices a c (η^2) D hD.measurable hslice


end KS.Stability
