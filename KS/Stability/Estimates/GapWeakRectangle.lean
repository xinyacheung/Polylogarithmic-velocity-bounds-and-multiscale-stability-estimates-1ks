import KS.Stability.Estimates.GapRectangleFields

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

private theorem absCont_of_continuous_derivative (f d : ℝ → ℝ) (a b : ℝ)
    (hd : ∀ t, HasDerivAt f (d t) t) (hdc : Continuous d) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨B, hB⟩ := isCompact_uIcc.bddAbove_image hdc.norm.continuousOn (f := fun t => ‖d t‖)
    (K := uIcc a b)
  let K : ℝ≥0 := ⟨max 0 B, le_max_left _ _⟩
  have hL : LipschitzOnWith K f (uIcc a b) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    have hbd := (hB (mem_image_of_mem _ ht)).trans (le_max_right 0 B)
    exact_mod_cast hbd
  exact hL.absolutelyContinuousOnInterval

/-- Space-time weak W1 on a physical compact rectangle. The spatial test has zero side traces;
the actual initial and terminal height storage is retained. -/
theorem physicalKSHeightGap_weak_rectangle_with_trace (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b c d : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) (hcd : c ≤ d)
    (ζ ζt ζx : ℝ × ℝ → ℝ)
    (hζ : Continuous ζ) (hζt : Continuous ζt) (hζx : Continuous ζx)
    (ht : ∀ t x, HasDerivAt (fun s => ζ (s, x)) (ζt (t, x)) t)
    (hx : ∀ t x, HasDerivAt (fun y => ζ (t, y)) (ζx (t, x)) x)
    (hxc : ∀ t, ζ (t, c) = 0) (hxd : ∀ t, ζ (t, d) = 0) :
    let Δ := physicalKSHeightGap φ₀ hφ h
    let p := physicalKSEnvelopeSlope φ₀ hφ h
    let J := fun t x => physicalKSHeightLinearTerm φ₀ hφ t x -
      physicalKSFootError φ₀ hφ h hab (t, x) + physicalKSFootGeometry φ₀ hφ h hab (t, x)
    (∫ x in c..d, Δ b x * ζ (b, x) - Δ a x * ζ (a, x)) +
      (∫ t in a..b, ∫ x in c..d, ζ (t, x) * ((deriv (Δ t) x) ^ 2 / 2)) =
      ∫ t in a..b, ∫ x in c..d, ζ (t, x) * J t x +
        Δ t x * (ζt (t, x) + p t x * ζx (t, x) - ζ (t, x) / h) := by
  dsimp only
  let S := Icc a b ×ˢ Icc c d
  let Δ := physicalKSHeightGap φ₀ hφ h
  let U := physicalKSHeightSlope φ₀ hφ
  let p := physicalKSEnvelopeSlope φ₀ hφ h
  let δ : ℝ × ℝ → ℝ := Function.uncurry Δ
  let u : ℝ × ℝ → ℝ := Function.uncurry U
  let P : ℝ × ℝ → ℝ := Function.uncurry p
  let D : ℝ × ℝ → ℝ := fun z => deriv (Δ z.1) z.2
  let J : ℝ × ℝ → ℝ := fun z => physicalKSHeightLinearTerm φ₀ hφ z.1 z.2 -
    physicalKSFootError φ₀ hφ h hab z + physicalKSFootGeometry φ₀ hφ h hab z
  let Q : ℝ × ℝ → ℝ := fun z => D z ^ 2 / 2
  let R : ℝ × ℝ → ℝ := fun z => J z + Q z - u z * D z
  let F : ℝ × ℝ → ℝ := fun z => δ z * ζt z
  let N : ℝ × ℝ → ℝ := fun z => R z * ζ z
  let W : ℝ × ℝ → ℝ := fun z => (J z - Q z) * ζ z
  let V : ℝ × ℝ → ℝ := fun z => D z * (P z * ζ z)
  let K : ℝ × ℝ → ℝ := fun z => δ z * (P z * ζx z - ζ z / h)
  let A : ℝ × ℝ → ℝ := fun z => ζ z * Q z
  let B : ℝ × ℝ → ℝ := fun z => ζ z * J z + δ z * (ζt z + P z * ζx z - ζ z / h)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨hδ, hu, hD, he, hec, hG⟩ := physicalKSHeightGap_rectangle_fields φ₀ hφ
    (c := c) (d := d) hh ha hab
  have hp : BoundedMeasurableOnRect S P := (hu.sub hD).congr (by
    intro z hz
    have hd := (physicalKSHeightGap_slope_identities φ₀ hφ hh (ha.trans_le hz.1.1) z.2).1.deriv
    change D z = u z - P z at hd
    change u z - D z = P z
    linarith only [hd])
  have hj : BoundedMeasurableOnRect S J := (he.sub hec).add hG
  have hq : BoundedMeasurableOnRect S Q :=
    ((hD.mul hD).mul (BoundedMeasurableOnRect.const (1 / 2))).congr
      (fun z _ => by dsimp [Q]; ring)
  have hζB := BoundedMeasurableOnRect.continuousOn hS hζ
  have hζtB := BoundedMeasurableOnRect.continuousOn hS hζt
  have hζxB := BoundedMeasurableOnRect.continuousOn hS hζx
  have hF : BoundedMeasurableOnRect S F := hδ.mul hζtB
  have hN : BoundedMeasurableOnRect S N := ((hj.add hq).sub (hu.mul hD)).mul hζB
  have hW : BoundedMeasurableOnRect S W := (hj.sub hq).mul hζB
  have hV : BoundedMeasurableOnRect S V := hD.mul (hp.mul hζB)
  have hζh := (hζB.mul (BoundedMeasurableOnRect.const h⁻¹)).congr
    (show EqOn (fun z => ζ z * h⁻¹) (fun z => ζ z / h) S from
      fun _ _ => (div_eq_mul_inv _ _).symm)
  have hK : BoundedMeasurableOnRect S K := hδ.mul ((hp.mul hζxB).sub hζh)
  have hA : BoundedMeasurableOnRect S A := hζB.mul hq
  have hB : BoundedMeasurableOnRect S B := (hζB.mul hj).add (hδ.mul ((hζtB.add (hp.mul hζxB)).sub hζh))
  have hsub : uIoc a b ×ˢ uIoc c d ⊆ S := by
    rw [uIoc_of_le hab, uIoc_of_le hcd]
    exact fun _ hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩
  have hswap (f : ℝ × ℝ → ℝ) (hf : BoundedMeasurableOnRect S f) :
      (∫ t in a..b, ∫ x in c..d, f (t, x)) = ∫ x in c..d, ∫ t in a..b, f (t, x) :=
    intervalIntegral_intervalIntegral_swap (F := fun t x => f (t, x))
      ((hf.integrableOn hS).mono_set hsub)
  let trace := fun x => Δ b x * ζ (b, x) - Δ a x * ζ (a, x)
  have hcΔ (t : ℝ) (htt : 0 < t) : Continuous (Δ t) := by
    change Continuous ((Function.uncurry Δ) ∘ fun x => (t, x))
    exact (physicalKSHeightGap_continuousOn_positive φ₀ hφ hh).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨htt, mem_univ _⟩)
  have hcTrace : Continuous trace :=
    ((hcΔ b (ha.trans_le hab)).mul (hζ.comp (continuous_const.prodMk continuous_id))).sub
      ((hcΔ a ha).mul (hζ.comp (continuous_const.prodMk continuous_id)))
  have hNi : IntervalIntegrable (fun x => ∫ t in a..b, N (t, x)) volume c d := by
    have hi : Integrable N ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hN.integrableOn hS).mono_set hsub
    rw [intervalIntegrable_iff]
    change Integrable (fun x => ∫ t in a..b, N (t, x)) (volume.restrict (uIoc c d))
    simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab] using hi.integral_prod_right
  have htime : (∫ t in a..b, ∫ x in c..d, F (t, x)) =
      (∫ x in c..d, trace x) - (∫ t in a..b, ∫ x in c..d, N (t, x)) := by
    rw [hswap F hF, hswap N hN, ← intervalIntegral.integral_sub (hcTrace.intervalIntegrable c d) hNi]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [physicalKSHeightGap_time_weak_material φ₀ hφ hh ha hab] with x htx _
    have hac := absCont_of_continuous_derivative (fun t => ζ (t, x)) (fun t => ζt (t, x))
      a b (fun t => ht t x) (hζt.comp (continuous_id.prodMk continuous_const))
    have hweak := (htx (fun t => ζ (t, x)) hac).2
    have hd (t : ℝ) : deriv (fun s => ζ (s, x)) t = ζt (t, x) := (ht t x).deriv
    simp only [hd] at hweak
    exact hweak
  have hspace (t : ℝ) (hti : t ∈ Icc a b) :
      (∫ x in c..d, N (t, x)) = (∫ x in c..d, W (t, x)) + ∫ x in c..d, K (t, x) := by
    have htt := ha.trans_le hti.1
    have htest := absCont_of_continuous_derivative (fun x => ζ (t, x)) (fun x => ζx (t, x))
      c d (hx t) (hζx.comp (continuous_const.prodMk continuous_id))
    obtain ⟨_, _, _, henv⟩ := physicalKSHeight_envelope_weak_spatial φ₀ hφ hh htt
    have hpa : AbsolutelyContinuousOnInterval (p t) c d := (henv c d).1
    obtain ⟨M, hM⟩ := physicalKSHeightGap_lipschitzOn_rectangle φ₀ hφ
      (c := c) (d := d) hh ha hab
    have hLΔ : LipschitzOnWith M (Δ t) (uIcc c d) := by
      rw [uIcc_of_le hcd]
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [dist_prod_same_left] using hM.dist_le_mul (t, x) ⟨hti, hx⟩ (t, y) ⟨hti, hy⟩
    have hΔa := hLΔ.absolutelyContinuousOnInterval
    have hζp := hpa.fun_mul htest
    have hVeq : (∫ x in c..d, V (t, x)) = -(∫ x in c..d, K (t, x)) := by
      have hi := hΔa.integral_mul_deriv_eq_deriv_mul hζp
      have hflux : (∫ x in c..d, Δ t x * deriv (fun y => p t y * ζ (t, y)) x) =
          ∫ x in c..d, K (t, x) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hpa.ae_differentiableAt] with x hp' hxi
        have hdi := ((hp' (uIoc_subset_uIcc hxi)).hasDerivAt.fun_mul (hx t x)).deriv
        have hsign := (physicalKSHeightGap_slope_identities φ₀ hφ hh htt x).2
        change deriv (p t) x * Δ t x = -(Δ t x / h) at hsign
        rw [hdi]
        dsimp [K, δ, P]
        calc
          _ = (deriv (p t) x * Δ t x) * ζ (t, x) + Δ t x * (p t x * ζx (t, x)) := by ring
          _ = _ := by rw [hsign]; ring
      rw [hflux] at hi
      simp only [hxc, hxd, mul_zero, sub_self, zero_sub] at hi
      change (∫ x in c..d, K (t, x)) = -(∫ x in c..d, V (t, x)) at hi
      linarith only [hi]
    have hn (x : ℝ) : N (t, x) = W (t, x) - V (t, x) := by
      have hs := (physicalKSHeightGap_slope_identities φ₀ hφ hh htt x).1.deriv
      change D (t, x) = u (t, x) - P (t, x) at hs
      unfold N R Q W V
      rw [show u (t, x) = D (t, x) + P (t, x) by linarith only [hs]]
      ring
    rw [show (fun x => N (t, x)) = fun x => W (t, x) - V (t, x) from funext hn]
    rw [intervalIntegral.integral_sub
      (hW.intervalIntegrable_slice hcd (fun x hx => ⟨hti, hx⟩))
      (hV.intervalIntegrable_slice hcd (fun x hx => ⟨hti, hx⟩)), hVeq]
    ring
  -- The remaining rearrangement is within the same measurable rectangle.
  have hsum (t : ℝ) (hti : t ∈ Icc a b) :
      (∫ x in c..d, N (t, x)) + (∫ x in c..d, F (t, x)) =
        (∫ x in c..d, B (t, x)) - ∫ x in c..d, A (t, x) := by
    rw [hspace t hti]
    have hsi (f : ℝ × ℝ → ℝ) (hf : BoundedMeasurableOnRect S f) :=
      hf.intervalIntegrable_slice hcd (fun x hx => ⟨hti, hx⟩)
    rw [← intervalIntegral.integral_add (hsi W hW) (hsi K hK),
      ← intervalIntegral.integral_add ((hsi W hW).add (hsi K hK)) (hsi F hF),
      ← intervalIntegral.integral_sub (hsi B hB) (hsi A hA)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [W, K, F, B, A]; ring
  have houter (f : ℝ × ℝ → ℝ) (hf : BoundedMeasurableOnRect S f) :
      IntervalIntegrable (fun t => ∫ x in c..d, f (t, x)) volume a b := by
    have hi : Integrable f ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hf.integrableOn hS).mono_set hsub
    rw [intervalIntegrable_iff]
    change Integrable (fun t => ∫ x in c..d, f (t, x)) (volume.restrict (uIoc a b))
    simpa only [intervalIntegral.integral_of_le hcd, uIoc_of_le hcd] using hi.integral_prod_left
  have htEq :
      (∫ t in a..b, ∫ x in c..d, N (t, x)) + (∫ t in a..b, ∫ x in c..d, F (t, x)) =
        (∫ t in a..b, ∫ x in c..d, B (t, x)) - ∫ t in a..b, ∫ x in c..d, A (t, x) := by
    rw [← intervalIntegral.integral_add (houter N hN) (houter F hF),
      ← intervalIntegral.integral_sub (houter B hB) (houter A hA)]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hsum t (by rwa [uIcc_of_le hab] at ht)
  change (∫ x in c..d, trace x) + (∫ t in a..b, ∫ x in c..d, A (t, x)) =
    ∫ t in a..b, ∫ x in c..d, B (t, x)
  linarith only [htEq, htime]

/-- The compact-test version follows by setting its two temporal traces to zero. -/
theorem physicalKSHeightGap_weak_rectangle (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b c d : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) (hcd : c ≤ d)
    (ζ ζt ζx : ℝ × ℝ → ℝ)
    (hζ : Continuous ζ) (hζt : Continuous ζt) (hζx : Continuous ζx)
    (ht : ∀ t x, HasDerivAt (fun s => ζ (s, x)) (ζt (t, x)) t)
    (hx : ∀ t x, HasDerivAt (fun y => ζ (t, y)) (ζx (t, x)) x)
    (hta : ∀ x, ζ (a, x) = 0) (htb : ∀ x, ζ (b, x) = 0)
    (hxc : ∀ t, ζ (t, c) = 0) (hxd : ∀ t, ζ (t, d) = 0) :
    let Δ := physicalKSHeightGap φ₀ hφ h
    let p := physicalKSEnvelopeSlope φ₀ hφ h
    let J := fun t x => physicalKSHeightLinearTerm φ₀ hφ t x -
      physicalKSFootError φ₀ hφ h hab (t, x) + physicalKSFootGeometry φ₀ hφ h hab (t, x)
    (∫ t in a..b, ∫ x in c..d, ζ (t, x) * ((deriv (Δ t) x) ^ 2 / 2)) =
      ∫ t in a..b, ∫ x in c..d, ζ (t, x) * J t x +
        Δ t x * (ζt (t, x) + p t x * ζx (t, x) - ζ (t, x) / h) := by
  simpa only [hta, htb, mul_zero, sub_self, intervalIntegral.integral_zero, zero_add] using
    physicalKSHeightGap_weak_rectangle_with_trace φ₀ hφ hh ha hab hcd ζ ζt ζx hζ hζt hζx
      ht hx hxc hxd

end KS.Stability
