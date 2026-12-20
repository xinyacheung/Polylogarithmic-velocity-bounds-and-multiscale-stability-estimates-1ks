import KS.Stability.Estimates.ConservativeJointJets
import KS.Stability.PhysicalSpace.LinearizedHeightCommutatorWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BoundedContinuousFunction Topology
namespace KS.Stability
set_option maxHeartbeats 800000 in
theorem slope_uniform_drift_commutator_on_tail (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (f : realL2Space) :
    ∃ (Z : C(Icc (δ : ℝ) (T : ℝ), H2)) (K : ℝ≥0),
      (∀ r, h2ToL2 (Z r) = slopeU φ₀ hφ s T f (includeTimeIntervalFrom δ T r)) ∧
      ∀ (r : Icc (δ : ℝ) (T : ℝ)) (ν : Measure ℝ) [IsProbabilityMeasure ν] {ε : ℝ},
        (∀ᵐ y ∂ν, |y| ≤ ε) →
        let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
        let z := fun x => (h2Representative0 (Z r) x).re
        let C := fun x => ∫ y, (U x - U (x-y)) * z (x-y) ∂ν
        Integrable (fun x => (C x)^2) volume ∧
          (∫ x, (C x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2 := by
  obtain ⟨Z, hZ⟩ := linearizedSlope_mild_exists_H2_tail T δ hδ (shiftedKSHeightSlope φ₀ hφ s T) (slopeU φ₀ hφ s T f) f.val ((((conservative_operator φ₀ hφ s T).choose_spec f).2 _).mpr rfl)
  have ha : 0 < (s : ℝ) + (δ : ℝ) := add_pos_of_nonneg_of_pos s.property hδ
  have hab : (s : ℝ) + (δ : ℝ) ≤ (s : ℝ) + (T : ℝ) := add_le_add (le_refl _) hδT
  obtain ⟨K, hK⟩ := physicalKSHeightSlope_uniform_lipschitz φ₀ hφ ha hab
  refine ⟨Z, K, hZ, ?_⟩
  intro r ν _ ε hν
  dsimp only
  let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
  let z := fun x => (h2Representative0 (Z r) x).re
  have hU : LipschitzWith K U := hK _ ⟨add_le_add (le_refl _) r.property.1,
    add_le_add (le_refl _) r.property.2⟩
  have hc : Continuous z := Complex.continuous_re.comp (h2Representative0 (Z r)).continuous
  have hz₂ : Integrable (fun x => (z x)^2) volume := by
    apply ((Lp.memLp (h2ToL2 (Z r))).norm.integrable_sq).mono'
      (hc.pow 2).aestronglyMeasurable
    filter_upwards [h2Representative0_ae (Z r)] with x hx
    change ‖(z x)^2‖ ≤ ‖(h2ToL2 (Z r)) x‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (z x)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (Complex.abs_re_le_norm _).trans_eq (congrArg norm hx)
  exact real_drift_average_commutator_l2 ν hν U z hU hc.measurable hz₂

set_option maxHeartbeats 800000 in
theorem slope_uniform_centered_kernel_commutator
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (f : realL2Space) :
    ∃ (Z : C(Icc (δ : ℝ) (T : ℝ), H2)) (K : ℝ≥0),
      (∀ r, h2ToL2 (Z r) = slopeU φ₀ hφ s T f (includeTimeIntervalFrom δ T r)) ∧
      ∀ (r : Icc (δ : ℝ) (T : ℝ)) (ρ : Schwartz) (ε : ℝ),
        (∀ y, 0 ≤ (ρ y).re) → (∫ y, (ρ y).re) = 1 →
        (∀ y, ε < |y| → (ρ y).re = 0) →
        let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
        let z := fun x => (h2Representative0 (Z r) x).re
        let C := fun x => ∫ y, (ρ (x-y)).re * ((U x - U y) * z y)
        Integrable (fun x => (C x)^2) volume ∧
          (∫ x, (C x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2 := by
  obtain ⟨Z, K, hZ, hK⟩ := slope_uniform_drift_commutator_on_tail φ₀ hφ s T δ hδ hδT f
  refine ⟨Z, K, hZ, ?_⟩
  intro r ρ ε hρ hm hr
  let ν := centeredHeightKernelMeasure ρ
  let hp : IsProbabilityMeasure ν := centeredHeightKernelMeasure_probability ρ hρ hm
  let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
  let z := fun x => (h2Representative0 (Z r) x).re
  have hC := @hK r ν hp ε (centeredHeightKernelMeasure_ae_radius ρ hr)
  have he : (fun x => ∫ y, (U x - U (x-y)) * z (x-y) ∂ν) =
      fun x => ∫ y, (ρ (x-y)).re * ((U x - U y) * z y) :=
    funext (centeredHeightKernelMeasure_commutator ρ hρ U z)
  let A := fun x => ∫ y, (U x - U (x-y)) * z (x-y) ∂ν
  let B := fun x => ∫ y, (ρ (x-y)).re * ((U x - U y) * z y)
  change Integrable (fun x => (A x)^2) volume ∧
    (∫ x, (A x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2 at hC
  change Integrable (fun x => (B x)^2) volume ∧
    (∫ x, (B x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2
  exact (show A = B from he) ▸ hC

set_option maxHeartbeats 800000 in
theorem slope_centered_kernel_commutator_window
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (f : realL2Space)
    (a₀ c₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (_hac₀ : (a₀ : ℝ) ≤ c₀) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let U := physicalKSHeightSlope φ₀ hφ
    let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ρ : Schwartz) (ε : ℝ),
      HasCompactSupport (ρ : ℝ → ℂ) →
      (∀ y, 0 ≤ (ρ y).re) → (∫ y, (ρ y).re) = 1 →
      (∀ y, ε < |y| → (ρ y).re = 0) →
      ∃ C : ℝ × ℝ → ℝ, Continuous C ∧
        (∀ t ∈ Icc a c, ∀ x, C (t,x) = centeredLinearizedHeightDriftError ρ (U t)
          (fun y => ((slopeU φ₀ hφ s T f (u t)) y).re) x) ∧
        Integrable (fun p => (C p)^2) μ ∧ ∫ p, (C p)^2 ∂μ ≤ B*ε^2 := by
  dsimp only
  let δ := timeNNReal a₀
  have hδ : 0 < δ := ha₀
  have hδT : δ ≤ T := a₀.property.2
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  let ν : Measure ℝ := volume.restrict (Ioc a c)
  let μ : Measure (ℝ × ℝ) := ν.prod volume
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let v := fun t : ℝ => Set.projIcc (δ : ℝ) (T : ℝ) hδT (t-s)
  let θ := fun t => (s : ℝ)+(v t : ℝ)
  let U := physicalKSHeightSlope φ₀ hφ
  let Uc : ℝ × ℝ → ℝ := fun p => U (θ p.1) p.2
  obtain ⟨Z,K,hZ,hK⟩ := slope_uniform_centered_kernel_commutator φ₀ hφ s T δ hδ hδT f
  let z : ℝ × ℝ → ℝ := fun p => (h2Representative0 (Z (v p.1)) p.2).re
  have hv : Continuous v := continuous_projIcc.comp (continuous_id.sub continuous_const)
  have hz : Continuous z := Complex.continuous_re.comp
    ((h2Representative0.continuous.comp (Z.continuous.comp (hv.comp continuous_fst))).eval continuous_snd)
  have hUc : Continuous Uc := by
    let g : ℝ × ℝ → ℝ × ℝ := fun p => (θ p.1,p.2)
    have hg : Continuous g := (continuous_const.add
      (continuous_subtype_val.comp (hv.comp continuous_fst))).prodMk continuous_snd
    have hu : ContinuousOn (Function.uncurry U) (Ioi (0 : ℝ) ×ˢ univ) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ₀ hφ 1 (by norm_num)))
    have hmap (p : ℝ × ℝ) : g p ∈ Ioi (0 : ℝ) ×ˢ univ := by
      have hδr : (0 : ℝ) < (δ : ℝ) := hδ
      have hpos : (0 : ℝ) < (s : ℝ)+(v p.1 : ℝ) :=
        add_pos_of_nonneg_of_pos s.property (hδr.trans_le (v p.1).property.1)
      exact ⟨hpos,mem_univ _⟩
    change Continuous (Function.uncurry U ∘ g)
    exact hu.comp_continuous hg hmap
  let N := (K : ℝ)^2*‖h2ToL2‖^2*‖Z‖^2
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨ν.real univ*N, mul_nonneg (by positivity) hN, ?_⟩
  intro ρ ε hcρ hρ hm hε
  let k := fun y => (ρ y).re
  let C := fun p : ℝ × ℝ => ∫ y, k (p.2-y)*((Uc p-Uc (p.1,y))*z (p.1,y))
  have hk : Continuous k := Complex.continuous_re.comp ρ.continuous
  have hkc : HasCompactSupport k := by
    obtain ⟨L,hL,hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hcρ
    exact exists_compact_iff_hasCompactSupport.mp ⟨L,hL,fun y hy => by
      change (ρ y).re = 0
      rw [hzero y hy,Complex.zero_re]⟩
  have hconv (G : ℝ × ℝ → ℝ) (hG : Continuous G) :
      Continuous (fun p : ℝ × ℝ => ∫ y, k (p.2-y)*G (p.1,y)) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hh := continuousOn_centered_integral_on_band G hG k hk hkc
      (show p.2-1 ≤ p.2+1 by linarith)
    exact hh.continuousAt (prod_mem_nhds univ_mem (Icc_mem_nhds (by linarith) (by linarith)))
  have hI (p : ℝ × ℝ) (G : ℝ × ℝ → ℝ) (hG : Continuous G) :
      Integrable (fun y => k (p.2-y)*G (p.1,y)) volume := by
    have hc : Continuous (fun y => k (p.2-y)*G (p.1,y)) :=
      (hk.comp (continuous_const.sub continuous_id)).mul
        (hG.comp (continuous_const.prodMk continuous_id))
    have hks : HasCompactSupport (fun y => k (p.2-y)) := by
      exact hkc.comp_homeomorph (Homeomorph.subLeft p.2)
    exact hc.integrable_of_hasCompactSupport (hks.mul_right)
  have hCe (p : ℝ × ℝ) : C p = Uc p*(∫ y, k (p.2-y)*z (p.1,y)) -
      ∫ y, k (p.2-y)*(Uc (p.1,y)*z (p.1,y)) := by
    dsimp only [C]
    have he : (fun y => k (p.2-y)*((Uc p-Uc (p.1,y))*z (p.1,y))) =
      fun y => Uc p*(k (p.2-y)*z (p.1,y))-k (p.2-y)*(Uc (p.1,y)*z (p.1,y)) :=
      funext fun y => by ring
    have hi₀ : Integrable (fun y => Uc p*(k (p.2-y)*z (p.1,y))) volume := (hI p z hz).const_mul _
    have hi₁ : Integrable (fun y => k (p.2-y)*(Uc (p.1,y)*z (p.1,y))) volume := hI p _ (hUc.mul hz)
    rw [he, integral_sub hi₀ hi₁,integral_const_mul]
  have hCc : Continuous C := by
    rw [funext hCe]
    exact (hUc.mul (hconv z hz)).sub (hconv _ (hUc.mul hz))
  have hCeq (t : ℝ) (ht : t ∈ Icc a c) (x : ℝ) :
      C (t,x) = centeredLinearizedHeightDriftError ρ (U t)
          (fun y => ((slopeU φ₀ hφ s T f (u t)) y).re) x := by
    have hvt : t - (s : ℝ) ∈ Icc (δ : ℝ) (T : ℝ) :=
      ⟨by have hh : (s : ℝ)+(a₀ : ℝ) ≤ t := ht.1; change (a₀ : ℝ) ≤ t-(s : ℝ); linarith,
        by have hh : t ≤ (s : ℝ)+(c₀ : ℝ) := ht.2; linarith [c₀.property.2]⟩
    have hut : t - (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨δ.property.trans hvt.1,hvt.2⟩
    have hvEq : (v t : ℝ) = t-(s : ℝ) := congrArg Subtype.val
      (Set.projIcc_of_mem (a := (δ : ℝ)) (b := (T : ℝ)) hδT hvt)
    have huEq : (u t : ℝ) = t-(s : ℝ) := congrArg Subtype.val
      (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hut)
    have htime : θ t = t := by
      change (s : ℝ)+(v t : ℝ) = t
      linarith only [hvEq]
    have hu : includeTimeIntervalFrom δ T (v t) = u t := by
      apply Subtype.ext
      change (v t : ℝ) = (u t : ℝ)
      exact hvEq.trans huEq.symm
    have hz' := hZ (v t)
    rw [hu] at hz'
    unfold C centeredLinearizedHeightDriftError
    apply integral_congr_ae
    filter_upwards [h2Representative0_ae (Z (v t))] with y hy
    dsimp only [Uc,z,k]
    rw [htime,hy,hz']
  have hslice (t : ℝ) : Integrable (fun x => (C (t,x))^2) volume ∧
      (∫ x, (C (t,x))^2) ≤ N*ε^2 := by
    have h := hK (v t) ρ ε hρ hm hε
    have hn (x : ℝ) : (z (t,x))^2 ≤ ‖h2Representative0 (Z (v t)) x‖^2 := by
      rw [← sq_abs ((h2Representative0 (Z (v t)) x).re)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hL : Integrable (fun x => ‖h2Representative0 (Z (v t)) x‖^2) volume := by
      refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (h2ToL2 (Z (v t))))).mp
        (Lp.memLp (h2ToL2 (Z (v t))))).congr ?_
      filter_upwards [h2Representative0_ae (Z (v t))] with x hx
      rw [hx]
    have hzint : Integrable (fun x => (z (t,x))^2) volume :=
      hL.mono' (((hz.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hn x)
    have hzbd : (∫ x, (z (t,x))^2) ≤ ‖h2ToL2 (Z (v t))‖^2 := by
      rw [l2_norm_sq_eq_integral]
      refine (integral_mono hzint hL hn).trans_eq ?_
      apply integral_congr_ae
      filter_upwards [h2Representative0_ae (Z (v t))] with x hx
      rw [hx]
    refine ⟨h.1,h.2.trans ?_⟩
    have hop : ‖h2ToL2 (Z (v t))‖ ≤ ‖h2ToL2‖*‖Z‖ :=
      (h2ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm Z _) (norm_nonneg _))
    calc
      _ ≤ ((K : ℝ)*ε)^2*(‖h2ToL2‖*‖Z‖)^2 :=
        mul_le_mul_of_nonneg_left (hzbd.trans (pow_le_pow_left₀ (norm_nonneg _) hop 2)) (sq_nonneg _)
      _ = _ := by dsimp only [N]; ring
  let F := fun p => (C p)^2
  have hF : Integrable F μ := by
    apply (integrable_prod_iff (hCc.pow 2).measurable.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (hslice t).1, ?_⟩
    have hm : AEStronglyMeasurable (fun t => ∫ x, ‖F (t,x)‖) ν :=
      (hCc.pow 2).norm.measurable.aestronglyMeasurable.integral_prod_right'
    apply (integrable_const (N*ε^2)).mono' hm
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hh : (∫ x, ‖F (t,x)‖) = ∫ x, (C (t,x))^2 :=
      integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (sq_nonneg (C (t,x))))
    rw [hh]
    exact (hslice t).2
  refine ⟨C,hCc,hCeq,hF,?_⟩
  rw [integral_prod _ hF]
  refine (integral_mono hF.integral_prod_left (integrable_const (N*ε^2))
    (fun t => (hslice t).2)).trans_eq ?_
  rw [integral_const,smul_eq_mul]
  ring

end KS.Stability
