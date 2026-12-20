import KS.Stability.FiniteIntervals.FrozenSupport
import KS.Stability.Estimates.EnvelopeSpatialSlope

open Set Filter
open scoped Topology

namespace KS.Stability

/-- At contact the actual derivative gives a supporting parabola;
only differentiability at the receiving contact is needed. -/
theorem twoFootEnvelope_contact_lower_parabola {H : ℝ → ℝ} {h L x u : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a-H b| ≤ L*|a-b|)
    (hcontact : twoFootEnvelope H h x = H x) (hu : HasDerivAt H u x) :
    ∀ z, H x+u*(z-x)-(z-x)^2/(2*h) ≤ H z := by
  let Q := fun z => H z + z ^ 2 / (2 * h)
  let d := u + x / h
  have hQ : HasDerivAt Q d x := hu.add (hasDerivAt_quadratic_lift h x)
  have hQlim := hasDerivAt_iff_tendsto_slope_left_right.mp hQ
  have hmono (a b : ℝ) (ha : a < x) (hb : x < b) :
      slope Q x a ≤ slope Q x b := by
    have hab : 0 < b - a := sub_pos.mpr (ha.trans hb)
    let w := (x - a) / (b - a)
    have hbar : x = (1 - w) * a + w * b := by
      dsimp [w]
      field_simp [hab.ne']
      ring
    have hle := twoFoot_canonical_envelope_le hh hLip (ha.trans hb) ha.le hb.le
    rw [hcontact, twoFootAction_eq_lifted hbar] at hle
    have hbound : Q x ≤ (1 - w) * Q a + w * Q b := by
      dsimp [Q]
      linarith only [hle]
    have hraw : Q x * (b - a) ≤ (b - x) * Q a + (x - a) * Q b := by
      have hmul := mul_le_mul_of_nonneg_right hbound hab.le
      have hW : w * (b - a) = x - a := by
        dsimp [w]
        exact div_mul_cancel₀ _ hab.ne'
      calc
        _ ≤ ((1 - w) * Q a + w * Q b) * (b - a) := hmul
        _ = (b - x) * Q a + (x - a) * Q b := by
          calc
            _ = ((b - a) - w * (b - a)) * Q a + (w * (b - a)) * Q b := by ring
            _ = _ := by rw [hW]; ring
    rw [slope_comm Q x a, slope_def_field, slope_def_field]
    apply (div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)).2
    nlinarith only [hraw]
  have hleft (a : ℝ) (ha : a < x) : slope Q x a ≤ d := by
    apply ge_of_tendsto hQlim.2
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact hmono a b ha hb
  have hright (b : ℝ) (hb : x < b) : d ≤ slope Q x b := by
    apply le_of_tendsto hQlim.1
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact hmono a b ha hb
  have hsupp (z : ℝ) : Q x + (z - x) * d ≤ Q z := by
    rcases lt_trichotomy z x with hz | rfl | hz
    · have hs := hleft z hz
      rw [slope_comm Q x z, slope_def_field] at hs
      have hn := (div_le_iff₀ (sub_pos.mpr hz)).1 hs
      linarith only [hn]
    · simp
    · have hs := hright z hz
      rw [slope_def_field] at hs
      have hn := (le_div_iff₀ (sub_pos.mpr hz)).1 hs
      linarith only [hn]
  intro z
  have E : Q x+(z-x)*d = H x+u*(z-x)-(z-x)^2/(2*h)+z^2/(2*h) := by
    dsimp [Q,d]
    field_simp [hh.ne']
    ring
  have H := hsupp z
  rw [E] at H
  dsimp [Q] at H
  linarith only [H]

/-- Every receiving point with the genuine finite buffer has an actual
supporting parabola whose height at the point is exactly the restricted
envelope value. At contact the slope is the true height derivative. -/
theorem twoFootEnvelopeIn_has_supporting_parabola {H : ℝ → ℝ} {a b h L x u : ℝ}
    (hab : a ≤ b) (hh : 0 < h) (hL : 0 < L)
    (hH : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |H y-H z| ≤ L*|y-z|)
    (hx : x ∈ Icc (a+4*h*L) (b-4*h*L))
    (hu : HasDerivAt H u x) :
    ∃ p, (twoFootEnvelopeIn H h a b x = H x → p = u) ∧
      ∀ z ∈ Icc a b, twoFootEnvelopeIn H h a b x + p*(z-x)-(z-x)^2/(2*h) ≤ H z := by
  let G := fun y => H (projIcc a b hab y)
  let C := twoFootEnvelope G h
  have hG (y z : ℝ) : |G y-G z| ≤ L*|y-z| :=
    clipped_height_lipschitz hab hL.le hH y z
  have hB : 0 < 4*h*L := by positivity
  have hxI : x ∈ Ioo a b := ⟨by linarith only [hx.1,hB],by linarith only [hx.2,hB]⟩
  have hEq (z : ℝ) (hz : z ∈ Icc a b) : G z = H z := by unfold G; rw [projIcc_of_mem hab hz]
  have hE : twoFootEnvelopeIn H h a b x = C x :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hh hab hL.le hH hx
  have heG : G x = H x := hEq x ⟨hxI.1.le,hxI.2.le⟩
  have hLe : C x ≤ G x := sub_nonneg.mp (twoFootEnvelope_gap_bound hh hG x).1
  rcases lt_or_eq_of_le hLe with hlt | hcontact
  · obtain ⟨l,r,hl,hr,hatt⟩ := twoFootEnvelope_interior_feet hh hG hlt
    let B := liftedChordSlope G h l r
    have hForm := (twoFootEnvelope_eq_on_chord hh hG hl hr hatt) x ⟨hl.le,hr.le⟩
    change C x = G l+l^2/(2*h)+(x-l)*B-x^2/(2*h) at hForm
    have hs (z : ℝ) := twoFootEnvelope_lifted_support hh hG hl hr hatt z
    refine ⟨B-x/h,fun e => False.elim (hlt.ne (hE.symm.trans (e.trans heG.symm))),?_⟩
    intro z hz
    rw [hE,hForm,← hEq z hz]
    have H := hs z
    change G l+l^2/(2*h)+(z-l)*B ≤ G z+z^2/(2*h) at H
    have E : G l+l^2/(2*h)+(x-l)*B-x^2/(2*h)+(B-x/h)*(z-x)-(z-x)^2/(2*h) =
        G l+l^2/(2*h)+(z-l)*B-z^2/(2*h) := by field_simp [hh.ne']; ring
    rw [E]
    linarith only [H]
  · have hNear : ∀ᶠ z in 𝓝 x, z ∈ Ioo a b := Ioo_mem_nhds hxI.1 hxI.2
    have hD : HasDerivAt G u x := hu.congr_of_eventuallyEq
      (hNear.mono fun z hz => hEq z ⟨hz.1.le,hz.2.le⟩)
    refine ⟨u,fun _ => rfl,?_⟩
    intro z hz
    rw [hE,hcontact,←hEq z hz]
    exact twoFootEnvelope_contact_lower_parabola hh hG hcontact hD z


end KS.Stability
