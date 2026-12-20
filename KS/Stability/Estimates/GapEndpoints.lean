import KS.Stability.Estimates.GapSpacetime

open Set Filter MeasureTheory
open scoped Topology

namespace KS.Stability

/-- A rational observation length is admissible only if the entire closed ray segment
from the observing point lies in the positive gap. -/
def positiveGapRay (f : ℝ × ℝ → ℝ) (dir : ℝ) (q : ℚ) (p : ℝ × ℝ) : Prop :=
  0 ≤ (q : ℝ) ∧ ∀ z ∈ Icc (0 : ℝ) (q : ℝ), 0 < f (p.1, p.2 + dir * z)

def gapRayRadii (f : ℝ × ℝ → ℝ) (dir : ℝ) (p : ℝ × ℝ) : Set ℝ :=
  {0} ∪ (fun q : ℚ => (q : ℝ)) '' {q | positiveGapRay f dir q p}

noncomputable def gapRayLength (f : ℝ × ℝ → ℝ) (dir : ℝ) (p : ℝ × ℝ) : ℝ :=
  sSup (gapRayRadii f dir p)

theorem isOpen_positiveGapRay {f : ℝ × ℝ → ℝ} (hf : Continuous f) (dir : ℝ) (q : ℚ) :
    IsOpen {p | positiveGapRay f dir q p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc : Continuous (fun w : (ℝ × ℝ) × ℝ => f (w.1.1, w.1.2 + dir * w.2)) :=
    hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add (continuous_const.mul continuous_snd)))
  have he := isCompact_Icc.eventually_forall_of_forall_eventually
    (x₀ := p) (P := fun a z => 0 < f (a.1, a.2 + dir * z))
    (fun z hz => hc.continuousAt.tendsto.eventually (Ioi_mem_nhds (hp.2 z hz)))
  exact he.mono fun _ hp' => And.intro hp.1 hp'

theorem measurable_gapRayLength {f : ℝ × ℝ → ℝ} (hf : Continuous f) (dir : ℝ)
    (hbd : ∀ p, BddAbove (gapRayRadii f dir p)) :
    Measurable (gapRayLength f dir) := by
  apply measurable_of_Ioi
  intro s
  have hSet : gapRayLength f dir ⁻¹' Ioi s =
      {p | s < (0 : ℝ)} ∪ ⋃ q : ℚ, {p | positiveGapRay f dir q p ∧ s < (q : ℝ)} := by
    ext p
    change s < sSup (gapRayRadii f dir p) ↔ _
    rw [lt_csSup_iff (hbd p) ⟨0, Or.inl rfl⟩]
    constructor
    · rintro ⟨z, hz, hsz⟩
      rcases hz with hz | ⟨q, hq, rfl⟩
      · exact Or.inl ((show z = 0 from hz) ▸ hsz)
      · exact Or.inr (mem_iUnion.mpr ⟨q, hq, hsz⟩)
    · rintro (hz | hq)
      · exact ⟨0, Or.inl rfl, hz⟩
      · obtain ⟨q, hp, hs⟩ := mem_iUnion.mp hq
        exact ⟨q, Or.inr ⟨q, hp, rfl⟩, hs⟩
  rw [hSet]
  have hzero : MeasurableSet {p : ℝ × ℝ | s < (0 : ℝ)} := MeasurableSet.const (s < 0)
  exact hzero.union (MeasurableSet.iUnion fun q =>
    (isOpen_positiveGapRay hf dir q).measurableSet.inter (MeasurableSet.const (s < (q : ℝ))))

private theorem gapRayRadii_le_of_zero {f : ℝ × ℝ → ℝ} {dir : ℝ} {p : ℝ × ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hz : f (p.1, p.2 + dir * R) = 0) :
    ∀ z ∈ gapRayRadii f dir p, z ≤ R := by
  rintro z (hz' | ⟨q, hq, rfl⟩)
  · exact (show z = 0 from hz') ▸ hR
  · by_contra! hv
    exact (not_lt_of_ge hz.le) (hq.2 R ⟨hR, hv.le⟩)

private theorem gapRayRadii_bdd_of_zero {f : ℝ × ℝ → ℝ} {dir : ℝ} {p : ℝ × ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hz : f (p.1, p.2 + dir * R) = 0) :
    BddAbove (gapRayRadii f dir p) :=
  ⟨R, gapRayRadii_le_of_zero hR hz⟩

theorem gapRayLength_eq_first_contact {f : ℝ × ℝ → ℝ} {dir : ℝ} {p : ℝ × ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hz : f (p.1, p.2 + dir * R) = 0)
    (hpos : ∀ z ∈ Ico (0 : ℝ) R, 0 < f (p.1, p.2 + dir * z)) :
    gapRayLength f dir p = R := by
  have hbd := gapRayRadii_bdd_of_zero hR hz
  apply le_antisymm
  · exact csSup_le ⟨0, Or.inl rfl⟩ (gapRayRadii_le_of_zero hR hz)
  · by_contra! hl
    have h0 : 0 ≤ gapRayLength f dir p := le_csSup hbd (Or.inl rfl)
    obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn hl
    have hq : positiveGapRay f dir q p :=
      ⟨h0.trans hq₀.le, fun z hz' => hpos z ⟨hz'.1, hz'.2.trans_lt hq₁⟩⟩
    exact (not_lt_of_ge (le_csSup hbd (Or.inr ⟨q, hq, rfl⟩))) hq₀

/-- The two measurable branches are defined globally using the clamped positive-time gap. -/
noncomputable def physicalKSLeftFoot (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h : ℝ) {a b : ℝ} (hab : a ≤ b)
    (p : ℝ × ℝ) : ℝ :=
  p.2 - gapRayLength (fun q => clampedPhysicalKSHeightGap φ₀ hφ h hab q.2 q.1) (-1) p

noncomputable def physicalKSRightFoot (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h : ℝ) {a b : ℝ} (hab : a ≤ b)
    (p : ℝ × ℝ) : ℝ :=
  p.2 + gapRayLength (fun q => clampedPhysicalKSHeightGap φ₀ hφ h hab q.2 q.1) 1 p

/-- Any actual maximal positive component identifies the radius definitions with its two feet. -/
theorem physicalKSFeet_eq_component (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b t x l r : ℝ} (hab : a ≤ b)
    (ht : t ∈ Icc a b) (hl : l ≤ x) (hr : x ≤ r)
    (hL : physicalKSHeightGap φ₀ hφ h t l = 0) (hR : physicalKSHeightGap φ₀ hφ h t r = 0)
    (hpos : ∀ y ∈ Ioo l r, 0 < physicalKSHeightGap φ₀ hφ h t y)
    (hcase : (l < x ∧ x < r) ∨ (l = x ∧ r = x)) :
    physicalKSLeftFoot φ₀ hφ h hab (t, x) = l ∧
      physicalKSRightFoot φ₀ hφ h hab (t, x) = r := by
  let f : ℝ × ℝ → ℝ := fun q => clampedPhysicalKSHeightGap φ₀ hφ h hab q.2 q.1
  have hf (y : ℝ) : f (t, y) = physicalKSHeightGap φ₀ hφ h t y := by
    dsimp [f, clampedPhysicalKSHeightGap]
    rw [Set.projIcc_of_mem hab ht]
  have hlZero : f (t, x + (-1) * (x - l)) = 0 := by
    rw [show x + (-1) * (x - l) = l by ring, hf, hL]
  have hrZero : f (t, x + 1 * (r - x)) = 0 := by
    rw [show x + 1 * (r - x) = r by ring, hf, hR]
  have hlPos (z : ℝ) (hz : z ∈ Ico (0 : ℝ) (x - l)) : 0 < f (t, x + (-1) * z) := by
    rw [hf]
    apply hpos
    rcases hcase with hs | hs
    · exact ⟨by linarith only [hz.2], by linarith only [hs.2, hz.1]⟩
    · have hz' := hz.2
      rw [hs.1] at hz'
      linarith only [hz', hz.1]
  have hrPos (z : ℝ) (hz : z ∈ Ico (0 : ℝ) (r - x)) : 0 < f (t, x + 1 * z) := by
    rw [hf]
    apply hpos
    rcases hcase with hs | hs
    · exact ⟨by linarith only [hs.1, hz.1], by linarith only [hz.2]⟩
    · have hz' := hz.2
      rw [hs.2] at hz'
      linarith only [hz', hz.1]
  have hlEq := gapRayLength_eq_first_contact (f := f) (dir := -1) (p := (t, x)) (sub_nonneg.mpr hl) hlZero hlPos
  have hrEq := gapRayLength_eq_first_contact (f := f) (dir := 1) (p := (t, x)) (sub_nonneg.mpr hr) hrZero hrPos
  change x - gapRayLength f (-1) (t, x) = l ∧ x + gapRayLength f 1 (t, x) = r
  rw [hlEq, hrEq]
  constructor <;> ring

theorem physicalKSFeet_measurable (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ} (hh : 0 < h)
    (ha : 0 < a) (hab : a ≤ b) :
    Measurable (physicalKSLeftFoot φ₀ hφ h hab) ∧
      Measurable (physicalKSRightFoot φ₀ hφ h hab) := by
  let f : ℝ × ℝ → ℝ := fun q => clampedPhysicalKSHeightGap φ₀ hφ h hab q.2 q.1
  have hf : Continuous f := by
    change Continuous (Function.uncurry (clampedPhysicalKSHeightGap φ₀ hφ h hab) ∘ Prod.swap)
    exact (clampedPhysicalKSHeightGap_continuous φ₀ hφ hh ha hab).comp continuous_swap
  obtain ⟨L, _, hLip⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ha hab
  have hbd (p : ℝ × ℝ) :
      BddAbove (gapRayRadii f (-1) p) ∧ BddAbove (gapRayRadii f 1 p) := by
    let s := Set.projIcc a b hab p.1
    let H := physicalKSHeight φ₀ hφ (s : ℝ)
    let C := twoFootEnvelope H h
    let x := p.2
    have hs : 0 < (s : ℝ) := ha.trans_le s.property.1
    have hL := hLip (s : ℝ) s.property
    have hu (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ hs y).1
    have hc := (twoFootEnvelope_gap_bound hh hL x).1
    have Hf (y : ℝ) : f (p.1, y) = H y - C y := rfl
    rcases lt_or_eq_of_le (sub_nonneg.mp hc) with hgap | hzero
    · obtain ⟨l, r, hl, hr, hcl, hcr, _, _⟩ :=
        twoFootEnvelope_gap_component_feet hh hL hu hgap
      constructor
      · apply gapRayRadii_bdd_of_zero (R := x - l) (sub_nonneg.mpr hl.le)
        change f (p.1, x + (-1) * (x - l)) = 0
        rw [show x + (-1) * (x - l) = l by ring, Hf]
        exact sub_eq_zero.mpr hcl.symm
      · apply gapRayRadii_bdd_of_zero (R := r - x) (sub_nonneg.mpr hr.le)
        change f (p.1, x + 1 * (r - x)) = 0
        rw [show x + 1 * (r - x) = r by ring, Hf]
        exact sub_eq_zero.mpr hcr.symm
    · have hz (dir : ℝ) : f (p.1, p.2 + dir * 0) = 0 := by
        rw [mul_zero, add_zero, Hf]
        exact sub_eq_zero.mpr hzero.symm
      exact ⟨gapRayRadii_bdd_of_zero (le_refl (0 : ℝ)) (hz (-1)),
        gapRayRadii_bdd_of_zero (le_refl (0 : ℝ)) (hz 1)⟩
  exact ⟨measurable_snd.sub (measurable_gapRayLength hf (-1) fun p => (hbd p).1),
    measurable_snd.add (measurable_gapRayLength hf 1 fun p => (hbd p).2)⟩

end KS.Stability
