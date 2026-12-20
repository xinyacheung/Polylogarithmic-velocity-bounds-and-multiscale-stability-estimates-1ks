import KS.Stability.Estimates.ClippedEnvelopeGeometryField
import KS.Stability.DeepWings.DeepColumnGeometricRate

open Set Filter MeasureTheory

namespace KS.Stability

/-- The nonnegative measurable geometry is the opening-length product
of the gap containing the actual point. -/
theorem finiteClippedEnvelopeGeometry_of_deep_gap {H : ℝ → ℝ → ℝ}
    {a b u v h L X : ℝ} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h) (hL : 0 < L)
    (hX : 0 < X)
    (hSpace : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      |H t x-H t y| ≤ L*|x-y|) {p : ℝ × ℝ}
    (hGap : X ≤ finiteClippedEnvelopeGap H hab huv h p) :
    X^2/(8*h^2*L^2) ≤ finiteClippedEnvelopeGeometry H hab huv h p ∧
      finiteClippedEnvelopeGeometry H hab huv h p ≤ 2*L^2 := by
  let G := fun x => H (projIcc a b hab p.1) (projIcc u v huv x)
  let C := twoFootEnvelope G h
  let f := finiteClippedEnvelopeGap H hab huv h
  let x := p.2
  have Hf (y : ℝ) : f (p.1,y) = G y-C y := rfl
  have hL' := clipped_height_lipschitz huv hL.le (hSpace _ (projIcc a b hab p.1).property)
  have hg : C x < G x := sub_pos.mp (hX.trans_le hGap)
  obtain ⟨l,r,hl,hr,hcl,hcr,hall,hatt⟩ :=
    twoFootEnvelope_gap_component_feet_of_lipschitz hh hL' hg
  have hLeft : gapRayLength f (-1) p = x-l := by
    refine gapRayLength_eq_first_contact (sub_nonneg.mpr hl.le) ?_ ?_
    · change f (p.1,x+(-1)*(x-l)) = 0
      rw [show x+(-1)*(x-l)=l by ring,Hf]
      exact sub_eq_zero.mpr hcl.symm
    · intro z hz
      change 0 < f (p.1,x+(-1)*z)
      rw [Hf]
      exact sub_pos.mpr (hall _ ⟨by linarith only [hz.2],by linarith only [hz.1,hr]⟩)
  have hRight : gapRayLength f 1 p = r-x := by
    refine gapRayLength_eq_first_contact (sub_nonneg.mpr hr.le) ?_ ?_
    · change f (p.1,x+1*(r-x)) = 0
      rw [show x+1*(r-x)=r by ring,Hf]
      exact sub_eq_zero.mpr hcr.symm
    · intro z hz
      change 0 < f (p.1,x+1*z)
      rw [Hf]
      exact sub_pos.mpr (hall _ ⟨by linarith only [hz.1,hl],by linarith only [hz.2]⟩)
  have hAt (y : ℝ) (hy : C y = G y) : X ≤ 2*L*|x-y| := by
    have H₁ := (le_abs_self (G x-G y)).trans (hL' x y)
    have H₂ := (neg_le_abs (C x-C y)).trans (twoFootEnvelope_space_lipschitz hh hL' x y)
    change X ≤ G x-C x at hGap
    linarith only [hGap,H₁,H₂,hy]
  have hD₁ : X/(2*L) ≤ x-l := by
    apply (div_le_iff₀ (by positivity)).2
    have H := hAt l hcl
    rw [abs_of_nonneg (sub_nonneg.mpr hl.le)] at H
    linarith only [H]
  have hD₂ : X/(2*L) ≤ r-x := by
    apply (div_le_iff₀ (by positivity)).2
    have H := hAt r hcr
    rw [abs_sub_comm x r,abs_of_nonneg (sub_nonneg.mpr hr.le)] at H
    linarith only [H]
  change _ ≤ gapRayLength f (-1) p*gapRayLength f 1 p/(2*h^2) ∧
    gapRayLength f (-1) p*gapRayLength f 1 p/(2*h^2) ≤ _
  rw [hLeft,hRight]
  constructor
  · have H := mul_le_mul hD₁ hD₂ (div_nonneg hX.le (by positivity)) (sub_nonneg.mpr hl.le)
    calc
      _ = (X/(2*L)*(X/(2*L)))/(2*h^2) := by field_simp [hh.ne',hL.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right H (by positivity)
  · let w := (x-l)/(r-l)
    have hlr : 0 < r-l := sub_pos.mpr (hl.trans hr)
    have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) hlr.le
    have hw₁ : w ≤ 1 := (div_le_one hlr).2 (by linarith only [hr])
    have hbar : x = (1-w)*l+w*r := by dsimp [w]; field_simp [hlr.ne']; ring
    have hSpan : r-l < 4*h*L := by
      by_contra! hWide
      have H := twoFootAction_span_bound hh hL' hl.le hr.le (hl.trans hr) hw₀ hw₁ hbar
      have hCoef : 0 ≤ 1/(2*h)-2*L/(r-l) := by
        apply sub_nonneg.mpr
        exact (div_le_div_iff₀ hlr (by positivity)).2 (by nlinarith only [hWide])
      have hPr := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)) hCoef
      rw [←hatt] at H
      exact False.elim (not_le_of_gt hg (by linarith only [hPr,H]))
    apply (div_le_iff₀ (by positivity : 0 < 2*h^2)).2
    have H := pow_le_pow_left₀ hlr.le hSpan.le 2
    nlinarith only [H,sq_nonneg ((x-l)-(r-x))]

/-- Use the genuine pointwise finite-domain depth in one time-space
integral, against the same square density as the material energy. -/
theorem finiteClippedEnvelopeGeometry_integrated_deep_gap {H : ℝ → ℝ → ℝ}
    {a b u v h L X : ℝ} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h) (hL : 0 < L) (hX : 0 < X)
    (hSpace : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |H t x-H t y| ≤ L*|x-y|)
    (μ : Measure (ℝ × ℝ)) (Y : ℝ × ℝ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hDeep : ∀ᵐ p ∂μ, Y p ≠ 0 → X ≤ finiteClippedEnvelopeGap H hab huv h p)
    (hMass : Integrable (fun p => (Y p)^2) μ)
    (hMeas : Measurable (finiteClippedEnvelopeGeometry H hab huv h)) :
    (θ/2*(X^2/(8*h^2*L^2)))*(∫ p,(Y p)^2 ∂μ) ≤
      ∫ p,θ/2*finiteClippedEnvelopeGeometry H hab huv h p*(Y p)^2 ∂μ := by
  have hGeom : Integrable (fun p => θ/2*finiteClippedEnvelopeGeometry H hab huv h p*(Y p)^2) μ := by
    refine (hMass.const_mul ((θ/2)*(2*L^2))).mono'
      ((measurable_const.mul hMeas).aestronglyMeasurable.mul hMass.aestronglyMeasurable) ?_
    filter_upwards [hDeep] with p hp
    by_cases hz : Y p = 0
    · simp [hz]
    · obtain ⟨hl,hu⟩ := finiteClippedEnvelopeGeometry_of_deep_gap hab huv hh hL hX hSpace (hp hz)
      have hn : 0 ≤ finiteClippedEnvelopeGeometry H hab huv h p := (by positivity : 0 ≤ X^2/(8*h^2*L^2)).trans hl
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ θ/2*finiteClippedEnvelopeGeometry H hab huv h p*(Y p)^2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (sq_nonneg _)
  rw [← integral_const_mul]
  apply integral_mono_ae (hMass.const_mul _) hGeom
  filter_upwards [hDeep] with p hp
  by_cases hz : Y p = 0
  · simp [hz]
  · have H := finiteClippedEnvelopeGeometry_of_deep_gap hab huv hh hL hX hSpace (hp hz)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.1 (by positivity)) (sq_nonneg _)


end KS.Stability
