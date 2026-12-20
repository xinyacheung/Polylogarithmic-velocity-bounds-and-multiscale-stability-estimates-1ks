import KS.Stability.Estimates.StrongJetPairing
import KS.Stability.PhysicalSpace.LinearizedHeightCommutatorWindow
import KS.Stability.PhysicalSpace.LinearizedHeightMollifier
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJetCoefficients

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace KS.Stability

/-- In the full-line rectangle limit, a uniform squared commutator bound
and strong convergence of the primitive suffice for the signed weighted pairing. -/
theorem vanish_commutator {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {l : Filter ι} (w : Ω → ℝ) (hw : MemLp w ∞ μ)
    (V C : ι → Ω → ℝ) (g : Ω → ℝ)
    (hV : ∀ i, MemLp (V i) 2 μ) (hC : ∀ i, MemLp (C i) 2 μ) (hg : MemLp g 2 μ)
    (hv : Tendsto (fun i => (hV i).toLp (V i)) l (𝓝 (hg.toLp g)))
    (ε : ι → ℝ) (hε : Tendsto ε l (𝓝 0)) (B : ℝ)
    (hbound : ∀ i, (∫ x, C i x ^ 2 ∂μ) ≤ B * (ε i)^2) :
    Tendsto (fun i => ∫ x, w x * V i x * C i x ∂μ) l (𝓝 0) := by
  have hz : MemLp (fun _ : Ω => (0 : ℝ)) 2 μ := by simp
  have hsmall : Tendsto (fun i => B*(ε i)^2) l (𝓝 0) := by
    simpa using (hε.pow 2).const_mul B
  have hlim := toLp_of_sq_error μ C (fun _ => 0) hC hz (by
    intro η hη
    filter_upwards [hsmall.eventually (gt_mem_nhds (sq_pos_of_pos hη))] with i hi
    simpa only [sub_zero] using (hbound i).trans hi.le)
  have hpair := strong_jet_pairing μ w hw _ _ _ _ hv hlim
  have he (f k : Ω → ℝ) (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
      (∫ x, w x * hf.toLp f x * hk.toLp k x ∂μ) = ∫ x, w x * f x * k x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hk.coeFn_toLp] with x hx hy
    rw [hx,hy]
  rw [he g (fun _ => 0) hg hz] at hpair
  simp only [mul_zero,integral_zero] at hpair
  exact hpair.congr (fun i => he (V i) (C i) (hV i) (hC i))


/-- Every choice of the commutator representative in the rectangle identity
obeys the same squared bound. No selection outside the slab enters it. -/
theorem all_rectangle_commutators (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (u v : TimeInterval T)
    (hu : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v) :
    let a := (s : ℝ)+(u : ℝ)
    let c := (s : ℝ)+(v : ℝ)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ρ : Schwartz) (ε : ℝ), HasCompactSupport (ρ : ℝ → ℂ) →
      (∀ y, 0 ≤ (ρ y).re) → (∫ y, (ρ y).re) = 1 → (∀ y, ε < |y| → (ρ y).re = 0) →
      ∀ C : ℝ × ℝ → ℝ,
      (∀ t ∈ Icc a c, ∀ x, C (t,x) = centeredLinearizedHeightDriftError ρ
        (physicalKSHeightSlope φ₀ hφ t) (fun y => (h1D1 (P (projIcc 0 (T : ℝ) T.property (t-s))) y).re) x) →
      MemLp C 2 μ ∧ ∫ p, (C p)^2 ∂μ ≤ B*ε^2 := by
  dsimp only
  let a := (s : ℝ)+(u : ℝ)
  let c := (s : ℝ)+(v : ℝ)
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
  obtain ⟨B,hB,hcap⟩ := hP.centered_kernel_commutator_window φ₀ hφ s T P₀ P u v hu huv
  refine ⟨B,hB,fun ρ ε hc hp hm hs C hC => ?_⟩
  obtain ⟨D,hD,he,hi,hd⟩ := hcap ρ ε hc hp hm hs
  have hdom : ∀ᵐ p ∂μ, p.1 ∈ Ioc a c :=
    (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ∈ Ioc a c)
      (measurableSet_Ioc.preimage measurable_fst)).mpr
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
        fun t ht => Eventually.of_forall fun _ => ht)
  have eq : C =ᵐ[μ] D := hdom.mono fun p ht =>
    (hC p.1 ⟨ht.1.le,ht.2⟩ p.2).trans (he p.1 ⟨ht.1.le,ht.2⟩ p.2).symm
  have hD₂ : MemLp D 2 μ := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mpr hi
  refine ⟨hD₂.ae_eq eq.symm, ?_⟩
  exact (integral_congr_ae (eq.mono fun p hp => congrArg (fun z : ℝ => z^2) hp)).le.trans hd


theorem actual_mollified_commutator_pairing (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (u v : TimeInterval T)
    (hu : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v) {h θ : ℝ} (hh : 0 < h) :
    let a := (s : ℝ)+(u : ℝ)
    let c := (s : ℝ)+(v : ℝ)
    let hac := add_le_add (le_refl (s : ℝ)) huv
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let F := physicalWeakJetCoefficients φ₀ hφ h θ hac
    let τ := fun t : ℝ => projIcc 0 (T : ℝ) T.property (t-s)
    let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
    let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (by dsimp [ε]; positivity)
    let V := fun n (p : ℝ × ℝ) => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel (ρ n)) ((s : ℝ)+(τ p.1 : ℝ)) p.2
    ∀ (C : ℕ → ℝ × ℝ → ℝ)
      (_ : ∀ n t, t ∈ Icc a c → ∀ x, C n (t,x) = centeredLinearizedHeightDriftError
        (ρ n) (physicalKSHeightSlope φ₀ hφ t) (fun y => (h1D1 (P (τ t)) y).re) x)
      (hV : ∀ n, MemLp (V n) 2 μ) (g : Lp ℝ 2 μ),
      Tendsto (fun n => (hV n).toLp (V n)) atTop (𝓝 g) →
      Tendsto (fun n => ∫ p, Real.exp (-2*F.1 p) * V n p * C n p ∂μ) atTop (𝓝 0) := by
  dsimp only
  intro C hC hV g hlim
  let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (hε n)
  obtain ⟨B,hB,hcap⟩ := all_rectangle_commutators φ₀ hφ s T P₀ P hP u v hu huv
  have hb (n : ℕ) := by
    obtain ⟨hc,_,hp,hm,hs⟩ := physicalLinearizedHeightMollifier_spec (ε n) (hε n)
    exact hcap (ρ n) (ε n) hc hp hm hs (C n) (hC n)
  have hac := add_le_add (le_refl (s : ℝ)) huv
  have ha := add_pos_of_nonneg_of_pos s.property hu
  let F := physicalWeakJetCoefficients φ₀ hφ h θ hac
  obtain ⟨hm,_,_,_⟩ := physicalWeakJetCoefficients_measurable φ₀ hφ (θ := θ) hh ha hac
  obtain ⟨K,_,hk⟩ := physicalWeakJetCoefficients_ae_bounded φ₀ hφ (θ := θ) hh ha hac
  have hw : MemLp (fun p => Real.exp (-2*F.1 p)) ∞
      ((volume.restrict (Ioc ((s : ℝ)+u) ((s : ℝ)+v))).prod (volume : Measure ℝ)) := by
    apply memLp_top_of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable
      (Real.exp (2*K))
    filter_upwards [hk] with p hp
    change ‖Real.exp (-2*F.1 p)‖ ≤ Real.exp (2*K)
    change |F.1 p| ≤ K ∧ _ at hp
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp hp.1).1]
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine vanish_commutator _ _ hw _ C (fun p => g p) hV (fun n => (hb n).1) (Lp.memLp g) ?_ ε ht B (fun n => (hb n).2)
  simpa only [Lp.toLp_coeFn] using hlim


end KS.Stability
