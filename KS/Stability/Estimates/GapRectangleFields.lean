import KS.Stability.Estimates.EnvelopeTransport

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- A function on a compact rectangle may be extended measurably for integration.
The bound is required only on that rectangle. -/
def BoundedMeasurableOnRect (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ g : ℝ × ℝ → ℝ, Measurable g ∧ EqOn g f S ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ z ∈ S, |f z| ≤ K

namespace BoundedMeasurableOnRect
variable {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}

theorem continuousOn (hS : IsCompact S) (hf : Continuous f) : BoundedMeasurableOnRect S f := by
  obtain ⟨K, hK⟩ := hS.bddAbove_image hf.abs.continuousOn
  exact ⟨f, hf.measurable, fun _ _ => rfl, max 0 K, le_max_left _ _,
    fun z hz => (hK (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩

theorem congr (hf : BoundedMeasurableOnRect S f) (h : EqOn f g S) :
    BoundedMeasurableOnRect S g := by
  obtain ⟨F, hF, hEq, K, hK, hb⟩ := hf
  exact ⟨F, hF, hEq.trans h, K, hK, fun z hz => h hz ▸ hb z hz⟩

theorem add (hf : BoundedMeasurableOnRect S f) (hg : BoundedMeasurableOnRect S g) :
    BoundedMeasurableOnRect S (fun z => f z + g z) := by
  obtain ⟨F, hF, hEq, K, hK, hb⟩ := hf
  obtain ⟨G, hG, hEq', L, hL, hb'⟩ := hg
  exact ⟨fun z => F z + G z, hF.add hG, fun _ hz => congrArg₂ (· + ·) (hEq hz) (hEq' hz),
    K + L, add_nonneg hK hL, fun z hz => (abs_add_le ..).trans (add_le_add (hb z hz) (hb' z hz))⟩

theorem mul (hf : BoundedMeasurableOnRect S f) (hg : BoundedMeasurableOnRect S g) :
    BoundedMeasurableOnRect S (fun z => f z * g z) := by
  obtain ⟨F, hF, hEq, K, hK, hb⟩ := hf
  obtain ⟨G, hG, hEq', L, hL, hb'⟩ := hg
  exact ⟨fun z => F z * G z, hF.mul hG, fun _ hz => congrArg₂ (· * ·) (hEq hz) (hEq' hz),
    K * L, mul_nonneg hK hL, fun z hz => by
      rw [abs_mul]
      exact mul_le_mul (hb z hz) (hb' z hz) (abs_nonneg _) hK⟩

theorem const (a : ℝ) : BoundedMeasurableOnRect S (fun _ => a) :=
  ⟨_, measurable_const, fun _ _ => rfl, |a|, abs_nonneg _, fun _ _ => le_rfl⟩

theorem neg (hf : BoundedMeasurableOnRect S f) : BoundedMeasurableOnRect S (fun z => -f z) :=
  ((const (-1)).mul hf).congr (fun _ _ => neg_one_mul _)

theorem sub (hf : BoundedMeasurableOnRect S f) (hg : BoundedMeasurableOnRect S g) :
    BoundedMeasurableOnRect S (fun z => f z - g z) :=
  (hf.add hg.neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem integrableOn (hf : BoundedMeasurableOnRect S f) (hS : IsCompact S) :
    IntegrableOn f S (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨F, hF, hEq, K, _, hb⟩ := hf
  have hᵢ : IntegrableOn F S (volume : Measure (ℝ × ℝ)) := by
    refine IntegrableOn.of_bound hS.measure_lt_top hF.aestronglyMeasurable K ?_
    apply (ae_restrict_iff' hS.isClosed.measurableSet).2
    exact Eventually.of_forall fun z hz => by simpa only [Real.norm_eq_abs, hEq hz] using hb z hz
  exact hᵢ.congr_fun hEq hS.isClosed.measurableSet

theorem intervalIntegrable_slice (hf : BoundedMeasurableOnRect S f) {t c d : ℝ}
    (hcd : c ≤ d) (hbox : ∀ x ∈ Icc c d, (t, x) ∈ S) :
    IntervalIntegrable (fun x => f (t, x)) volume c d := by
  obtain ⟨F, hF, hEq, K, _, hb⟩ := hf
  have hᵢ : IntegrableOn (fun x => F (t, x)) (Icc c d) volume := by
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
      (hF.comp measurable_prodMk_left).aestronglyMeasurable K ?_
    apply (ae_restrict_iff' measurableSet_Icc).2
    exact Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs, hEq (hbox x hx)]
      exact hb _ (hbox x hx)
  have hh := hᵢ.congr_fun (fun x hx => hEq (hbox x hx)) measurableSet_Icc
  rw [intervalIntegrable_iff, uIoc_of_le hcd]
  exact hh.mono_set Ioc_subset_Icc_self

end BoundedMeasurableOnRect

/-- Both measurable feet remain in the common physical foot box, including at contact. -/
theorem physicalKSFeet_in_common_box (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b t x L : ℝ} (hh : 0 < h)
    (hab : a ≤ b) (ht : t ∈ Icc a b) (ht₀ : 0 < t) (hL : 0 ≤ L)
    (hLip : ∀ y z, |physicalKSHeight φ₀ hφ t y - physicalKSHeight φ₀ hφ t z| ≤ L * |y - z|) :
    physicalKSLeftFoot φ₀ hφ h hab (t, x) ∈ Icc (x - 4 * h * L) x ∧
      physicalKSRightFoot φ₀ hφ h hab (t, x) ∈ Icc x (x + 4 * h * L) := by
  let H := physicalKSHeight φ₀ hφ t
  let C := twoFootEnvelope H h
  have hU (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ ht₀ y).1
  rcases lt_or_eq_of_le (sub_nonneg.mp (twoFootEnvelope_gap_bound hh hLip x).1) with hs | hs
  · obtain ⟨l, r, hl, hr, hcl, hcr, hall, hatt⟩ :=
      twoFootEnvelope_gap_component_feet hh hLip hU hs
    have hrl : 0 < r - l := sub_pos.mpr (hl.trans hr)
    let w := (x - l) / (r - l)
    have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) hrl.le
    have hw₁ : w ≤ 1 := (div_le_one hrl).2 (by linarith only [hr])
    have hbar : x = (1 - w) * l + w * r := by
      dsimp [w]
      field_simp [hrl.ne']
      ring
    have hB := twoFootAction_span_bound hh hLip hl.le hr.le (hl.trans hr) hw₀ hw₁ hbar
    have hs' : r - l < 4 * h * L := by
      by_contra! hn
      have hcoef : 0 ≤ 1 / (2 * h) - 2 * L / (r - l) := by
        apply sub_nonneg.mpr
        exact (div_le_div_iff₀ hrl (by positivity)).2 (by nlinarith only [hn])
      have hterm := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)) hcoef
      rw [← hatt] at hB
      exact False.elim (not_le_of_gt hs (by linarith only [hterm, hB]))
    obtain ⟨hle, hre⟩ := physicalKSFeet_eq_component φ₀ hφ hab ht hl.le hr.le
      (sub_eq_zero.mpr hcl.symm) (sub_eq_zero.mpr hcr.symm)
      (fun _ hy => sub_pos.mpr (hall _ hy)) (Or.inl ⟨hl, hr⟩)
    rw [hle, hre]
    exact ⟨⟨by linarith only [hs', hr], hl.le⟩, ⟨hr.le, by linarith only [hs', hl]⟩⟩
  · have hz : physicalKSHeightGap φ₀ hφ h t x = 0 := sub_eq_zero.mpr hs.symm
    obtain ⟨hle, hre⟩ := physicalKSFeet_eq_component φ₀ hφ hab ht le_rfl le_rfl hz hz
      (fun _ hy => (lt_irrefl x (hy.1.trans hy.2)).elim) (Or.inr ⟨rfl, rfl⟩)
    rw [hle, hre]
    have hn : 0 ≤ 4 * h * L := by positivity
    exact ⟨⟨by linarith only [hn], le_rfl⟩, ⟨le_rfl, by linarith only [hn]⟩⟩

/-- Actual KS material coefficients have bounded measurable representatives on each positive rectangle. -/
theorem physicalKSHeightGap_rectangle_fields (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b c d : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    let S := Icc a b ×ˢ Icc c d
    let Δ := physicalKSHeightGap φ₀ hφ h
    let U := physicalKSHeightSlope φ₀ hφ
    BoundedMeasurableOnRect S (Function.uncurry Δ) ∧
      BoundedMeasurableOnRect S (Function.uncurry U) ∧
      BoundedMeasurableOnRect S (fun z => deriv (Δ z.1) z.2) ∧
      BoundedMeasurableOnRect S (Function.uncurry (physicalKSHeightLinearTerm φ₀ hφ)) ∧
      BoundedMeasurableOnRect S (physicalKSFootError φ₀ hφ h hab) ∧
      BoundedMeasurableOnRect S (physicalKSFootGeometry φ₀ hφ h hab) := by
  dsimp only
  let S := Icc a b ×ˢ Icc c d
  let Δ := physicalKSHeightGap φ₀ hφ h
  let U := physicalKSHeightSlope φ₀ hφ
  let e := physicalKSHeightLinearTerm φ₀ hφ
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let cl : ℝ × ℝ → ℝ × ℝ := fun p => (Set.projIcc a b hab p.1, p.2)
  have hc : Continuous cl :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hcl (z : ℝ × ℝ) : cl z ∈ Ioi (0 : ℝ) ×ˢ univ :=
    ⟨ha.trans_le (Set.projIcc a b hab z.1).property.1, mem_univ _⟩
  have hagree (z : ℝ × ℝ) (hz : z.1 ∈ Icc a b) : cl z = z := by
    dsimp [cl]
    rw [Set.projIcc_of_mem hab hz]
  have hUc : ContinuousOn (Function.uncurry U) (Ioi (0 : ℝ) ×ˢ univ) := by
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ₀ hφ 1 (by norm_num)))
  have hec : ContinuousOn (Function.uncurry e) (Ioi (0 : ℝ) ×ˢ univ) :=
    physicalKSHeightLinearTerm_continuousOn_positive φ₀ hφ
  have hΔc : ContinuousOn (Function.uncurry Δ) (Ioi (0 : ℝ) ×ˢ univ) :=
    physicalKSHeightGap_continuousOn_positive φ₀ hφ hh
  have hpass (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (Ioi (0 : ℝ) ×ˢ univ)) :
      BoundedMeasurableOnRect S f :=
    (BoundedMeasurableOnRect.continuousOn hS (hf.comp_continuous hc hcl)).congr
      (fun z hz => congrArg f (hagree z hz.1))
  obtain ⟨L, hL₀, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ha hab
  refine ⟨hpass _ hΔc, hpass _ hUc, ?_, hpass _ hec, ?_, ?_⟩
  · let Δc : ℝ → ℝ → ℝ := fun t x => Δ (Set.projIcc a b hab t) x
    have hcΔ : Continuous (Function.uncurry Δc) := by
      change Continuous (Function.uncurry Δ ∘ cl)
      exact hΔc.comp_continuous hc hcl
    refine ⟨fun z => deriv (Δc z.1) z.2, measurable_deriv_with_param hcΔ, ?_,
      2 * L, by positivity, ?_⟩
    · intro z hz
      have hEq : Δc z.1 = Δ z.1 := by
        funext x
        dsimp [Δc]
        rw [Set.projIcc_of_mem hab hz.1]
      change deriv (Δc z.1) z.2 = deriv (Δ z.1) z.2
      rw [hEq]
    · intro z hz
      let K : ℝ≥0 := ⟨2 * L, by positivity⟩
      have hD : LipschitzWith K (Δ z.1) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [Real.dist_eq, Real.dist_eq]
        change |Δ z.1 x - Δ z.1 y| ≤ (2 * L) * |x - y|
        have hx := hL z.1 hz.1 x y
        have hy := twoFootEnvelope_space_lipschitz hh (hL z.1 hz.1) x y
        rw [show Δ z.1 x - Δ z.1 y =
          (physicalKSHeight φ₀ hφ z.1 x - physicalKSHeight φ₀ hφ z.1 y) -
          (twoFootEnvelope (physicalKSHeight φ₀ hφ z.1) h x -
           twoFootEnvelope (physicalKSHeight φ₀ hφ z.1) h y) by
          unfold Δ physicalKSHeightGap
          ring]
        exact (abs_sub _ _).trans (by linarith only [hx, hy])
      have hb := norm_deriv_le_of_lipschitz (x₀ := z.2) hD
      change ‖deriv (Δ z.1) z.2‖ ≤ 2 * L at hb
      simpa only [Real.norm_eq_abs] using hb
  · let E := Function.uncurry e ∘ cl
    have hE : Continuous E := hec.comp_continuous hc hcl
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
      (f := fun z => |E z|) (K := Icc a b ×ˢ Icc (c - 4 * h * L) (d + 4 * h * L))
      hE.abs.continuousOn
    let M := max 0 B
    refine ⟨_, physicalKSFootError_measurable φ₀ hφ hh ha hab, fun _ _ => rfl,
      M, le_max_left _ _, ?_⟩
    rintro ⟨t, x⟩ hz
    let l := physicalKSLeftFoot φ₀ hφ h hab (t, x)
    let r := physicalKSRightFoot φ₀ hφ h hab (t, x)
    obtain ⟨hl, hr⟩ := physicalKSFeet_in_common_box φ₀ hφ hh hab hz.1
      (ha.trans_le hz.1.1) hL₀ (hL t hz.1)
    have hlen : 0 ≤ 4 * h * L := by positivity
    have hb (y : ℝ) (hy : y ∈ Icc (c - 4 * h * L) (d + 4 * h * L)) : |E (t, y)| ≤ M :=
      (hB (mem_image_of_mem _ (show (t, y) ∈ Icc a b ×ˢ Icc (c - 4 * h * L) (d + 4 * h * L) from ⟨hz.1, hy⟩))).trans (le_max_right _ _)
    change |(if l < r then (1 - (x - l) / (r - l)) * E (t, l) +
      (x - l) / (r - l) * E (t, r) else E (t, x))| ≤ M
    split_ifs with h
    · let w := (x - l) / (r - l)
      have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr h.le)
      have hw₁ : 0 ≤ 1 - w :=
        sub_nonneg.mpr ((div_le_one (sub_pos.mpr h)).2 (by linarith only [hl.2, hr.1]))
      have hbl := hb l ⟨by linarith only [hz.2.1, hl.1], by linarith only [hz.2.2, hl.2, hlen]⟩
      have hbr := hb r ⟨by linarith only [hz.2.1, hr.1, hlen], by linarith only [hz.2.2, hr.2]⟩
      change |(1 - w) * E (t, l) + w * E (t, r)| ≤ M
      calc
        _ ≤ |(1 - w) * E (t, l)| + |w * E (t, r)| := abs_add_le ..
        _ ≤ (1 - w) * M + w * M := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₀]
          exact add_le_add (mul_le_mul_of_nonneg_left hbl hw₁) (mul_le_mul_of_nonneg_left hbr hw₀)
        _ = M := by ring
    · exact hb x ⟨by linarith only [hz.2.1, hlen], by linarith only [hz.2.2, hlen]⟩
  · let R := 4 * h * L
    refine ⟨_, physicalKSFootGeometry_measurable φ₀ hφ hh ha hab, fun _ _ => rfl,
      R ^ 2 / (2 * h ^ 2), by positivity, ?_⟩
    rintro ⟨t, x⟩ hz
    obtain ⟨hl, hr⟩ := physicalKSFeet_in_common_box φ₀ hφ hh hab hz.1
      (ha.trans_le hz.1.1) hL₀ (hL t hz.1)
    unfold physicalKSFootGeometry
    have hl₀ := sub_nonneg.mpr hl.2
    have hr₀ := sub_nonneg.mpr hr.1
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hl₀ hr₀) (by positivity))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_two]
    exact mul_le_mul (by dsimp [R]; linarith only [hl.1])
      (by dsimp [R]; linarith only [hr.2]) hr₀ (by dsimp [R]; positivity)

end KS.Stability
