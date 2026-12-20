import KS.Stability.PhysicalSpace.HeightWeightAllLineBounds
import KS.Stability.Estimates.GapRectangleFields

open Set Filter MeasureTheory
open scoped NNReal

namespace KS.Stability

/-- Use a real time clamp and a measurable second-weight-slope
representative for the full-line limit on a fixed positive slab. -/
noncomputable def physicalWeakJetCoefficients (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h θ : ℝ) {a c : ℝ} (hac : a ≤ c) :=
  let τ := fun t => (Set.projIcc a c hac t : ℝ)
  let Δ := fun t x => clampedPhysicalKSHeightGap φ₀ hφ h hac x t
  let U := fun t x => physicalKSHeightSlope φ₀ hφ (τ t) x
  let b := fun t x => (θ/2)*Δ t x
  let q := fun t x => deriv (U t) x
  let A := fun t x => deriv (b t) x
  let A₁ := fun t x => (θ/2)*(if 0 < Δ t x then q t x + 1/h else 0)
  let M := fun p : ℝ × ℝ => (θ/2) *
    (physicalKSHeightLinearTerm φ₀ hφ (τ p.1) p.2 -
      physicalKSFootError φ₀ hφ h hac p + physicalKSFootGeometry φ₀ hφ h hac p +
      (deriv (Δ p.1) p.2)^2/2)
  (Function.uncurry b, Function.uncurry A, Function.uncurry A₁,
    fun p : ℝ × ℝ => q p.1 p.2/2 - M p)

set_option maxHeartbeats 1600000 in
theorem physicalWeakJetCoefficients_measurable (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ a c : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) :
    let F := physicalWeakJetCoefficients φ₀ hφ h θ hac
    Measurable F.1 ∧ Measurable F.2.1 ∧ Measurable F.2.2.1 ∧
      Measurable F.2.2.2 := by
  let τ := fun t => (Set.projIcc a c hac t : ℝ)
  let cl := fun p : ℝ × ℝ => (τ p.1,p.2)
  let Δ := fun t x => clampedPhysicalKSHeightGap φ₀ hφ h hac x t
  let U := fun t x => physicalKSHeightSlope φ₀ hφ (τ t) x
  let b := fun t x => (θ/2)*Δ t x
  let q := fun t x => deriv (U t) x
  have hc : Continuous cl :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hcl (p : ℝ × ℝ) : cl p ∈ Ioi (0 : ℝ) ×ˢ univ := by
    have ht : a ≤ τ p.1 := (Set.projIcc a c hac p.1).property.1
    exact ⟨ha.trans_le ht,mem_univ _⟩
  have hU₀ : ContinuousOn (Function.uncurry (physicalKSHeightSlope φ₀ hφ))
      (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ₀ hφ 1 (by norm_num)))
  have hU : Continuous (Function.uncurry U) := by
    change Continuous (Function.uncurry (physicalKSHeightSlope φ₀ hφ) ∘ cl)
    exact hU₀.comp_continuous hc hcl
  have hΔ : Continuous (Function.uncurry Δ) := by
    change Continuous (Function.uncurry (clampedPhysicalKSHeightGap φ₀ hφ h hac) ∘ Prod.swap)
    exact (clampedPhysicalKSHeightGap_continuous φ₀ hφ hh ha hac).comp continuous_swap
  have hb : Continuous (Function.uncurry b) := continuous_const.mul hΔ
  have he : Continuous (fun p : ℝ × ℝ => physicalKSHeightLinearTerm φ₀ hφ (τ p.1) p.2) := by
    change Continuous (Function.uncurry (physicalKSHeightLinearTerm φ₀ hφ) ∘ cl)
    exact (physicalKSHeightLinearTerm_continuousOn_positive φ₀ hφ).comp_continuous hc hcl
  have hq : Measurable (Function.uncurry q) := measurable_deriv_with_param (f := U) hU
  have hA := measurable_deriv_with_param (f := b) hb
  let ν : ℝ × ℝ → ℝ := fun p => if 0 < Δ p.1 p.2 then q p.1 p.2 + 1/h else 0
  have hδs : MeasurableSet {p : ℝ × ℝ | 0 < Δ p.1 p.2} :=
    measurableSet_lt (measurable_const (a := (0 : ℝ))) hΔ.measurable
  have hν : Measurable ν := Measurable.ite hδs (hq.add_const (1/h)) measurable_const
  have hec := physicalKSFootError_measurable φ₀ hφ hh ha hac
  have hG := physicalKSFootGeometry_measurable φ₀ hφ hh ha hac
  have hd : Measurable (fun p : ℝ × ℝ => deriv (Δ p.1) p.2) := measurable_deriv_with_param (f := Δ) hΔ
  let M : ℝ × ℝ → ℝ := fun p => (θ/2) *
    (physicalKSHeightLinearTerm φ₀ hφ (τ p.1) p.2 - physicalKSFootError φ₀ hφ h hac p +
      physicalKSFootGeometry φ₀ hφ h hac p + (deriv (Δ p.1) p.2)^2/2)
  have hM : Measurable M :=
    (((he.measurable.sub hec).add hG).add ((hd.pow_const 2).div_const 2)).const_mul (θ/2)
  have hm : Measurable (fun p => q p.1 p.2/2-M p) := (hq.div_const 2).sub hM
  change Measurable (Function.uncurry b) ∧ Measurable (fun p : ℝ × ℝ => deriv (b p.1) p.2) ∧
    Measurable (fun p => (θ/2)*ν p) ∧ Measurable (fun p => q p.1 p.2/2-M p)
  exact ⟨hb.measurable,hA,hν.const_mul (θ/2),hm⟩

/-- Within one spatial slice of the real slab, the measurable
representative is exactly the required second weak weight slope. -/
theorem physicalWeakJetCoefficients_second_ae_space (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ a c t : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) (ht : t ∈ Icc a c) :
    deriv (deriv (physicalKSHeightWeight φ₀ hφ h θ t)) =ᵐ[volume]
      (fun x => (physicalWeakJetCoefficients φ₀ hφ h θ hac).2.2.1 (t,x)) := by
  let Δ := physicalKSHeightGap φ₀ hφ h t
  let b := physicalKSHeightWeight φ₀ hφ h θ t
  have he : b = fun x => (θ/2)*Δ x := rfl
  have hA : deriv b = fun x => (θ/2)*deriv Δ x :=
    funext fun x => by rw [he, deriv_const_mul_field]
  have hν (x : ℝ) : deriv (deriv b) x = (θ/2)*deriv (deriv Δ) x := by
    rw [hA, deriv_const_mul_field]
  filter_upwards [physicalKSHeightGap_second_deriv_ae_space φ₀ hφ hh (ha.trans_le ht.1)] with x hx
  change deriv (deriv b) x = _
  rw [hν]
  simp only [physicalWeakJetCoefficients,clampedPhysicalKSHeightGap,Function.uncurry,Set.projIcc_of_mem hac ht]
  change (θ/2)*deriv (deriv Δ) x =
    (θ/2)*(if 0 < Δ x then deriv (physicalKSHeightSlope φ₀ hφ t) x+1/h else 0)
  exact congrArg (fun q' => (θ/2)*q') hx


/-- Bounds for the same coefficient tuple over the full line on one
positive physical time slab. Material boundedness uses the proven
material equation and the true whole-line first-weight bounds. -/
theorem physicalWeakJetCoefficients_ae_bounded (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ a c : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) :
    let F := physicalWeakJetCoefficients φ₀ hφ h θ hac
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ p ∂((volume.restrict (Ioc a c)).prod (volume : Measure ℝ)),
      |F.1 p| ≤ B ∧ |F.2.1 p| ≤ B ∧ |F.2.2.1 p| ≤ B ∧ |F.2.2.2 p| ≤ B := by
  dsimp only
  let F := physicalWeakJetCoefficients φ₀ hφ h θ hac
  let Δ := physicalKSHeightGap φ₀ hφ h
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let U := physicalKSHeightSlope φ₀ hφ
  let q := fun t x => deriv (U t) x
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
  obtain ⟨B,hB,hcap⟩ := physicalKSHeightWeight_all_line_bounds φ₀ hφ (θ := θ) hh ha hac
  obtain ⟨L,hL,hUbound⟩ := physicalKSHeightSlope_uniform_bound φ₀ hφ ha hac
  obtain ⟨K,hK⟩ := physicalKSHeightSlope_uniform_lipschitz φ₀ hφ ha hac
  let C := B+|θ/2| * ((K : ℝ)+1/h)+(K : ℝ)/2+B+L*B
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  have hμ : μ = ((volume : Measure ℝ).prod volume).restrict (Ioc a c ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ _
  have hdom : ∀ᵐ p ∂μ, p.1 ∈ Ioo a c := by
    have hu : ∀ᵐ t ∂(volume.restrict (Ioc a c)), t ∈ Ioo a c := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
      exact ae_restrict_mem measurableSet_Ioo
    exact (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ∈ Ioo a c)
      (measurableSet_Ioo.preimage measurable_fst)).mpr
      (hu.mono fun t ht => Eventually.of_forall fun _ => ht)
  have heq : ∀ᵐ p ∂μ, p.1 ∈ Ioo a c →
      deriv (fun s => b s p.2) p.1 + U p.1 p.2 * deriv (b p.1) p.2 =
        (θ / 2) * (physicalKSHeightLinearTerm φ₀ hφ p.1 p.2 -
          physicalKSFootError φ₀ hφ h hac p + physicalKSFootGeometry φ₀ hφ h hac p +
            (deriv (Δ p.1) p.2) ^ 2 / 2) := by
    rw [hμ]
    exact ae_restrict_of_ae (physicalKSHeightWeight_material_ae φ₀ hφ (θ := θ) hh ha hac)
  filter_upwards [hdom,heq] with p hp he
  have ht : p.1 ∈ Icc a c := ⟨hp.1.le,hp.2.le⟩
  have hq : |q p.1 p.2| ≤ (K : ℝ) := by
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := p.2) (hK p.1 ht)
  have hU₀ : |U p.1 p.2| ≤ L := hUbound p.1 ht p.2
  obtain ⟨hbc,hAc,_,htc⟩ := hcap p.1 ht p.2
  have hM : |deriv (fun s => b s p.2) p.1 + U p.1 p.2*deriv (b p.1) p.2| ≤ B+L*B := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add htc (mul_le_mul hU₀ hAc (abs_nonneg _) hL)
  have hν : |(θ/2)*(if 0 < Δ p.1 p.2 then q p.1 p.2 + 1/h else 0)| ≤
      |θ/2| * ((K : ℝ)+1/h) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    split_ifs
    · exact (abs_add_le _ _).trans (add_le_add hq (by rw [abs_of_pos (one_div_pos.mpr hh)]))
    · rw [abs_zero]
      positivity
  change |F.1 p| ≤ C ∧ |F.2.1 p| ≤ C ∧ |F.2.2.1 p| ≤ C ∧ |F.2.2.2 p| ≤ C
  have he' := he hp
  simp only [F,physicalWeakJetCoefficients,clampedPhysicalKSHeightGap,Function.uncurry,
    Set.projIcc_of_mem hac ht]
  have hNon : 0 ≤ |θ/2| * ((K : ℝ)+1/h) := by positivity
  have hLB : 0 ≤ L*B := mul_nonneg hL hB
  have hK0 : 0 ≤ (K : ℝ) := K.property
  have hbC : B ≤ C := by dsimp only [C]; linarith only [hB,hK0,hNon,hLB]
  refine ⟨hbc.trans hbC,hAc.trans hbC,hν.trans ?_,?_⟩
  · dsimp only [C]; linarith only [hB,hK0,hNon,hLB]
  · change |q p.1 p.2/2 - _| ≤ C
    rw [← he']
    apply (abs_sub _ _).trans
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [C]
    linarith only [hq,hM,hB,hNon,hLB]

/-- On its physical slab the clamped coefficient fields agree with the
original coefficients. The fourth entry retains both signed material
terms exactly. -/
theorem physicalWeakJetCoefficients_on_window (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h θ : ℝ) {a c t : ℝ}
    (hac : a ≤ c) (ht : t ∈ Icc a c) (x : ℝ) :
    let F := physicalWeakJetCoefficients φ₀ hφ h θ hac
    let Δ := physicalKSHeightGap φ₀ hφ h
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let U := physicalKSHeightSlope φ₀ hφ
    F.1 (t,x) = b t x ∧ F.2.1 (t,x) = deriv (b t) x ∧
      F.2.2.2 (t,x) = deriv (U t) x/2 - (θ/2) *
        (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t,x) +
          physicalKSFootGeometry φ₀ hφ h hac (t,x) + (deriv (Δ t) x)^2/2) := by
  simp only [physicalWeakJetCoefficients,clampedPhysicalKSHeightGap,Function.uncurry,
    Set.projIcc_of_mem hac ht]
  exact ⟨rfl,rfl,trivial⟩

end KS.Stability
