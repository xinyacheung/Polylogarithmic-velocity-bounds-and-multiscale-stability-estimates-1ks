import KS.Stability.FiniteIntervals.LocalDeepGeometry
import KS.Stability.Estimates.TwoFootTimeRegularity
import KS.Stability.Estimates.GapEndpoints

open Set Filter MeasureTheory
open scoped NNReal

namespace KS.Stability

/-- Clip coordinates only for evaluation of the finite envelope.
The underlying KS solution and its evolution are never extended. -/
noncomputable def finiteClippedEnvelopeGap (H : ℝ → ℝ → ℝ)
    {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) (h : ℝ) (z : ℝ × ℝ) : ℝ :=
  let G := fun x => H (projIcc a b hab z.1) (projIcc u v huv x)
  G z.2-twoFootEnvelope G h z.2

noncomputable def finiteClippedEnvelopeGeometry
    (H : ℝ → ℝ → ℝ) {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) (h : ℝ) (z : ℝ × ℝ) : ℝ :=
  let f := finiteClippedEnvelopeGap H hab huv h
  gapRayLength f (-1) z * gapRayLength f 1 z / (2*h^2)

private theorem joint_lipschitz_of_fixed_slice_lipschitz (F : ℝ → ℝ → ℝ) (K L : NNReal)
    (ht : ∀ x, LipschitzWith K (fun t => F t x))
    (hx : ∀ t, LipschitzWith L (F t)) :
    LipschitzWith (K+L) (fun z : ℝ × ℝ => F z.1 z.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have Ht := (ht z.2).dist_le_mul z.1 w.1
  have Hx := (hx w.1).dist_le_mul z.2 w.2
  rw [Prod.dist_eq,NNReal.coe_add]
  calc
    _ ≤ dist (F z.1 z.2) (F w.1 z.2)+dist (F w.1 z.2) (F w.1 w.2) := dist_triangle _ _ _
    _ ≤ (K : ℝ)*dist z.1 w.1+(L : ℝ)*dist z.2 w.2 := add_le_add Ht Hx
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) K.coe_nonneg)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) L.coe_nonneg)

private theorem finite_gapRayRadii_bdd_of_zero {f : ℝ × ℝ → ℝ} {dir : ℝ} {p : ℝ × ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hz : f (p.1,p.2+dir*R) = 0) :
    BddAbove (gapRayRadii f dir p) := by
  refine ⟨R,?_⟩
  rintro z (h0 | ⟨q,hq,rfl⟩)
  · exact (show z = 0 from h0) ▸ hR
  · by_contra! h
    exact (not_lt_of_ge hz.le) (hq.2 R ⟨hR,h.le⟩)

theorem finiteClippedEnvelopeRays_measurable (H : ℝ → ℝ → ℝ)
    {a b u v h : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h)
    (hT : ∀ y ∈ Icc u v, LipschitzOnWith K (fun t => H t y) (Icc a b))
    (hX : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |H t x-H t y| ≤ (L : ℝ)*|x-y|) :
    Continuous (finiteClippedEnvelopeGap H hab huv h) ∧
      Measurable (gapRayLength (finiteClippedEnvelopeGap H hab huv h) (-1)) ∧
      Measurable (gapRayLength (finiteClippedEnvelopeGap H hab huv h) 1) := by
  let G := fun t x => H (projIcc a b hab t) (projIcc u v huv x)
  let C := fun t => twoFootEnvelope (G t) h
  let f := finiteClippedEnvelopeGap H hab huv h
  have hGL (t x y : ℝ) : |G t x-G t y| ≤ (L : ℝ)*|x-y| :=
    clipped_height_lipschitz huv L.coe_nonneg (hX _ (projIcc a b hab t).property) x y
  have hGT (x : ℝ) : LipschitzWith K (fun t => G t x) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    have H := (LipschitzWith.projIcc hab).dist_le_mul t s
    simp only [NNReal.coe_one,one_mul,Subtype.dist_eq] at H
    exact ((hT _ (projIcc u v huv x).property).dist_le_mul _ (projIcc a b hab t).property
      _ (projIcc a b hab s).property).trans (mul_le_mul_of_nonneg_left H K.coe_nonneg)
  have hCL (t : ℝ) : LipschitzWith L (C t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq] using twoFootEnvelope_space_lipschitz hh (hGL t) x y
  have hCT (x : ℝ) : LipschitzWith K (fun t => C t x) := by
    rw [← lipschitzOnWith_univ]
    exact twoFootEnvelope_lipschitzOn_time hh
      (fun s _ => hGL s) (fun y _ => (hGT y).lipschitzOnWith)
  have hc : Continuous f := by
    have H₁ := joint_lipschitz_of_fixed_slice_lipschitz G K L hGT (fun t =>
      LipschitzWith.of_dist_le_mul (fun x y => by simpa only [Real.dist_eq] using hGL t x y))
    have H₂ := joint_lipschitz_of_fixed_slice_lipschitz C K L hCT hCL
    exact H₁.continuous.sub H₂.continuous
  refine ⟨hc,?_⟩
  have hbd (p : ℝ × ℝ) :
      BddAbove (gapRayRadii f (-1) p) ∧ BddAbove (gapRayRadii f 1 p) := by
    have Hf (y : ℝ) : f (p.1,y) = G p.1 y-C p.1 y := rfl
    have h := sub_nonneg.mp (twoFootEnvelope_gap_bound hh (hGL p.1) p.2).1
    rcases lt_or_eq_of_le h with hg | hz
    · obtain ⟨l,r,hl,hr,hcl,hcr,_,_⟩ :=
        twoFootEnvelope_gap_component_feet_of_lipschitz hh (hGL p.1) hg
      constructor
      · apply finite_gapRayRadii_bdd_of_zero (R := p.2-l) (sub_nonneg.mpr hl.le)
        rw [show p.2+(-1)*(p.2-l)=l by ring,Hf]
        exact sub_eq_zero.mpr hcl.symm
      · apply finite_gapRayRadii_bdd_of_zero (R := r-p.2) (sub_nonneg.mpr hr.le)
        rw [show p.2+1*(r-p.2)=r by ring,Hf]
        exact sub_eq_zero.mpr hcr.symm
    · have h0 (d : ℝ) : f (p.1,p.2+d*0) = 0 := by
        rw [mul_zero,add_zero,Hf]
        exact sub_eq_zero.mpr hz.symm
      exact ⟨finite_gapRayRadii_bdd_of_zero le_rfl (h0 (-1)),finite_gapRayRadii_bdd_of_zero le_rfl (h0 1)⟩
  exact ⟨measurable_gapRayLength hc (-1) (fun p => (hbd p).1),
    measurable_gapRayLength hc 1 (fun p => (hbd p).2)⟩

theorem finiteClippedEnvelopeGeometry_measurable (H : ℝ → ℝ → ℝ)
    {a b u v h : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h)
    (hT : ∀ y ∈ Icc u v, LipschitzOnWith K (fun t => H t y) (Icc a b))
    (hX : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |H t x-H t y| ≤ (L : ℝ)*|x-y|) :
    Continuous (finiteClippedEnvelopeGap H hab huv h) ∧
      Measurable (finiteClippedEnvelopeGeometry H hab huv h) := by
  obtain ⟨hc,hl,hr⟩ := finiteClippedEnvelopeRays_measurable H hab huv hh hT hX
  exact ⟨hc,(hl.mul hr).div_const _⟩


end KS.Stability
