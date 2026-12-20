import KS.Stability.Estimates.TwoFootAttainment
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology

namespace KS.Stability

/-- At contact, the tangent to the lifted height supports the lifted two-foot envelope. -/
theorem twoFootEnvelope_contact_hasDerivAt {H : ℝ → ℝ} {h L x u : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|)
    (hcontact : twoFootEnvelope H h x = H x) (hu : HasDerivAt H u x) :
    HasDerivAt (twoFootEnvelope H h) u x := by
  let Q := fun z => H z + z ^ 2 / (2 * h)
  let C := fun z => twoFootEnvelope H h z + z ^ 2 / (2 * h)
  let d := u + x / h
  have hQ : HasDerivAt Q d x := hu.add (hasDerivAt_quadratic_lift h x)
  have hQlim := hasDerivAt_iff_tendsto_slope_left_right.mp hQ
  have heq : C x = Q x := by dsimp [C, Q]; rw [hcontact]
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
  have hbelow (z : ℝ) : Q x + (z - x) * d ≤ C z := by
    have hlow : Q x + (z - x) * d - z ^ 2 / (2 * h) ≤ twoFootEnvelope H h z := by
      apply le_csInf
      · refine ⟨H z, z, z, 0, le_rfl, le_rfl, le_rfl, zero_le_one, by ring, ?_⟩
        simp [twoFootAction]
      rintro a ⟨l, r, w, _, _, hw₀, hw₁, hbar, rfl⟩
      rw [twoFootAction_eq_lifted hbar]
      change _ ≤ (1 - w) * Q l + w * Q r - z ^ 2 / (2 * h)
      have hL := mul_le_mul_of_nonneg_left (hsupp l) (sub_nonneg.mpr hw₁)
      have hR := mul_le_mul_of_nonneg_left (hsupp r) hw₀
      nlinarith only [hL, hR, congrArg (fun v : ℝ => v * d) hbar]
    dsimp [C]
    linarith only [hlow]
  have habove (z : ℝ) : C z ≤ Q z := by
    have hz := (twoFootEnvelope_gap_bound hh hLip z).1
    dsimp [C, Q]
    linarith only [hz]
  have hC : HasDerivAt C d x := by
    apply hasDerivAt_iff_tendsto_slope_left_right.mpr
    constructor
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hQlim.1 tendsto_const_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rw [slope_comm Q x z, slope_comm C x z, slope_def_field, slope_def_field, heq]
        exact div_le_div_of_nonneg_right (sub_le_sub_left (habove z) _) (sub_nonneg.mpr hz.le)
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rw [slope_comm C x z, slope_def_field, heq]
        apply (div_le_iff₀ (sub_pos.mpr hz)).2
        linarith only [hbelow z]
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQlim.2
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rw [slope_def_field, heq]
        apply (le_div_iff₀ (sub_pos.mpr hz)).2
        linarith only [hbelow z]
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rw [slope_def_field, slope_def_field, heq]
        exact div_le_div_of_nonneg_right (sub_le_sub_right (habove z) _) (sub_nonneg.mpr hz.le)
  have hout := hC.fun_sub (hasDerivAt_quadratic_lift h x)
  have hd : d - x / h = u := by dsimp [d]; ring
  rw [hd] at hout
  exact hout.congr_of_eventuallyEq (Eventually.of_forall fun y => by dsimp [C]; ring)

/-- The common chord slope formula extends to both actual contact endpoints. -/
theorem twoFootEnvelope_deriv_on_attained_chord {H U : ℝ → ℝ} {h L x l r : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|)
    (hU : ∀ y, HasDerivAt H (U y) y) (hl : l < x) (hr : x < r)
    (hatt : twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l))) :
    twoFootEnvelope H h l = H l ∧ twoFootEnvelope H h r = H r ∧
      ∀ y ∈ Icc l r, deriv (twoFootEnvelope H h) y = liftedChordSlope H h l r - y / h := by
  have hlr := hl.trans hr
  have hformula := twoFootEnvelope_eq_on_chord hh hLip hl hr hatt
  have hSame (y : ℝ) (hy : y ∈ Icc l r) :
      twoFootEnvelope H h y = twoFootAction H h y l r ((y - l) / (r - l)) :=
    (hformula y hy).trans (twoFoot_canonical_action_eq hh hlr).symm
  have hcl : twoFootEnvelope H h l = H l := by
    simpa [twoFootAction] using hSame l ⟨le_rfl, hlr.le⟩
  have hcr : twoFootEnvelope H h r = H r := by
    simpa [twoFootAction, div_self (sub_pos.mpr hlr).ne'] using hSame r ⟨hlr.le, le_rfl⟩
  obtain ⟨hTl, hTr⟩ := twoFootEnvelope_foot_tangents hh hLip hl hr hatt (hU l) (hU r)
  refine ⟨hcl, hcr, ?_⟩
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hly
  · rw [(twoFootEnvelope_contact_hasDerivAt hh hLip hcl (hU l)).deriv]
    linarith only [hTl]
  rcases eq_or_lt_of_le hy.2 with rfl | hyr
  · rw [(twoFootEnvelope_contact_hasDerivAt hh hLip hcr (hU y)).deriv]
    linarith only [hTr]
  exact (twoFootEnvelope_hasDerivAt_of_interior_feet hh hLip hly hyr (hSame y hy)).deriv

/-- A spatial Lipschitz constant for the actual height slope and the quadratic lift
give a global Lipschitz constant for the envelope slope. -/
theorem twoFootEnvelope_deriv_lipschitz_bound {H U : ℝ → ℝ} {h L K : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|)
    (hU : ∀ y, HasDerivAt H (U y) y)
    (hULip : ∀ a b, |U a - U b| ≤ K * |a - b|) :
    ∀ a b, |deriv (twoFootEnvelope H h) a - deriv (twoFootEnvelope H h) b| ≤
      max K h⁻¹ * |a - b| := by
  let C := twoFootEnvelope H h
  let q := deriv C
  let B := max K h⁻¹
  have hC (x : ℝ) : C x ≤ H x := sub_nonneg.mp (twoFootEnvelope_gap_bound hh hLip x).1
  have hcontact (x : ℝ) (hx : C x = H x) : q x = U x :=
    (twoFootEnvelope_contact_hasDerivAt hh hLip hx (hU x)).deriv
  have hpairs (x : ℝ) (hx : C x < H x) :
      ∃ l r b : ℝ, l < x ∧ x < r ∧ C l = H l ∧ C r = H r ∧
        ∀ y ∈ Icc l r, q y = b - y / h := by
    obtain ⟨l, r, hl, hr, hatt⟩ := twoFootEnvelope_interior_feet hh hLip hx
    obtain ⟨hcl, hcr, hform⟩ := twoFootEnvelope_deriv_on_attained_chord hh hLip hU hl hr hatt
    exact ⟨l, r, liftedChordSlope H h l r, hl, hr, hcl, hcr, hform⟩
  have hSame (a b p : ℝ) (hab : a ≤ b) (ha : q a = p - a / h) (hb : q b = p - b / h) :
      |q a - q b| ≤ B * (b - a) := by
    rw [ha, hb, show (p - a / h) - (p - b / h) = (b - a) / h by ring]
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hh.le), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hab)
  have hpair_contact (a b : ℝ) (hab : a ≤ b) (ha : C a = H a) (hb : C b = H b) :
      |q a - q b| ≤ B * (b - a) := by
    rw [hcontact a ha, hcontact b hb]
    have h := hULip a b
    rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hab))
  have hjoin (a b c : ℝ)
      (hab : |q a - q b| ≤ B * (b - a)) (hbc : |q b - q c| ≤ B * (c - b)) :
      |q a - q c| ≤ B * (c - a) := by
    calc
      _ = |(q a - q b) + (q b - q c)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hab, hbc])
  have hto (a b : ℝ) (hab : a ≤ b) (ha : C a = H a) : |q a - q b| ≤ B * (b - a) := by
    rcases lt_or_eq_of_le (hC b) with hb | hb
    · obtain ⟨l, r, p, hl, hr, hcl, _, hform⟩ := hpairs b hb
      by_cases hal : a ≤ l
      · exact hjoin a l b (hpair_contact a l hal ha hcl)
          (hSame l b p hl.le (hform l ⟨le_rfl, hl.le.trans hr.le⟩)
            (hform b ⟨hl.le, hr.le⟩))
      · exact hSame a b p hab (hform a ⟨le_of_not_ge hal, hab.trans hr.le⟩)
          (hform b ⟨hl.le, hr.le⟩)
    · exact hpair_contact a b hab ha hb
  have hordered (a b : ℝ) (hab : a ≤ b) : |q a - q b| ≤ B * (b - a) := by
    rcases lt_or_eq_of_le (hC a) with ha | ha
    · obtain ⟨l, r, p, hl, hr, _, hcr, hform⟩ := hpairs a ha
      by_cases hbr : b ≤ r
      · exact hSame a b p hab (hform a ⟨hl.le, hr.le⟩) (hform b ⟨hl.le.trans hab, hbr⟩)
      · exact hjoin a r b (hSame a r p hr.le (hform a ⟨hl.le, hr.le⟩)
          (hform r ⟨hl.le.trans hr.le, le_rfl⟩)) (hto r b (le_of_not_ge hbr) hcr)
    · exact hto a b hab ha
  intro a b
  change |q a - q b| ≤ B * |a - b|
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hordered a b hab
  · rw [abs_sub_comm (q a) (q b), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hordered b a hba

theorem twoFootEnvelope_differentiable {H U : ℝ → ℝ} {h L : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|)
    (hU : ∀ y, HasDerivAt H (U y) y) : Differentiable ℝ (twoFootEnvelope H h) := by
  intro x
  rcases lt_or_eq_of_le (sub_nonneg.mp (twoFootEnvelope_gap_bound hh hLip x).1) with hx | hx
  · obtain ⟨l, r, hl, hr, hatt⟩ := twoFootEnvelope_interior_feet hh hLip hx
    exact (twoFootEnvelope_hasDerivAt_of_interior_feet hh hLip hl hr hatt).differentiableAt
  · exact (twoFootEnvelope_contact_hasDerivAt hh hLip hx (hU x)).differentiableAt

/-- An attained chord may cross other contact points. The nearest contacts on both sides
are the actual endpoints of the open gap containing the evaluation point. -/
theorem twoFootEnvelope_gap_component_feet {H U : ℝ → ℝ} {h L x : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|)
    (hU : ∀ y, HasDerivAt H (U y) y) (hgap : twoFootEnvelope H h x < H x) :
    ∃ l r : ℝ, l < x ∧ x < r ∧ twoFootEnvelope H h l = H l ∧ twoFootEnvelope H h r = H r ∧
      (∀ y ∈ Ioo l r, twoFootEnvelope H h y < H y) ∧
      twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l)) := by
  let C := twoFootEnvelope H h
  obtain ⟨a, b, ha, hb, hatt⟩ := twoFootEnvelope_interior_feet hh hLip hgap
  obtain ⟨hca, hcb, _⟩ := twoFootEnvelope_deriv_on_attained_chord hh hLip hU ha hb hatt
  have hForm := twoFootEnvelope_eq_on_chord hh hLip ha hb hatt
  have hcC : Continuous C := (twoFootEnvelope_differentiable hh hLip hU).continuous
  have hcH : Continuous H := Differentiable.continuous (fun y => (hU y).differentiableAt)
  let S := {y | C y = H y}
  have hS : IsClosed S := isClosed_eq hcC hcH
  have hLc : IsCompact (Icc a x ∩ S) := isCompact_Icc.inter_right hS
  have hRc : IsCompact (Icc x b ∩ S) := isCompact_Icc.inter_right hS
  obtain ⟨l, hl⟩ := hLc.exists_isGreatest ⟨a, ⟨le_rfl, ha.le⟩, hca⟩
  obtain ⟨r, hr⟩ := hRc.exists_isLeast ⟨b, ⟨hb.le, le_rfl⟩, hcb⟩
  have hcl : C l = H l := hl.1.2
  have hcr : C r = H r := hr.1.2
  have hlx : l < x := lt_of_le_of_ne hl.1.1.2 (fun he => hgap.ne (he ▸ hcl))
  have hxr : x < r := lt_of_le_of_ne hr.1.1.1 (fun he => hgap.ne (he.symm ▸ hcr))
  refine ⟨l, r, hlx, hxr, hcl, hcr, ?_, ?_⟩
  · intro y hy
    have hle := sub_nonneg.mp (twoFootEnvelope_gap_bound hh hLip y).1
    refine lt_of_le_of_ne hle (fun hcy => ?_)
    rcases le_total y x with hyx | hxy
    · exact (not_le_of_gt hy.1) (hl.2 ⟨⟨hl.1.1.1.trans hy.1.le, hyx⟩, hcy⟩)
    · exact (not_le_of_gt hy.2) (hr.2 ⟨⟨hxy, hy.2.le.trans hr.1.1.2⟩, hcy⟩)
  · let w := (x - l) / (r - l)
    have hbar : x = (1 - w) * l + w * r := by
      dsimp [w]
      field_simp [(sub_pos.mpr (hlx.trans hxr)).ne']
      ring
    have hbForm (z : ℝ) (hz : z ∈ Icc a b) :
        C z + z ^ 2 / (2 * h) =
          H a + a ^ 2 / (2 * h) + (z - a) * liftedChordSlope H h a b := by
      linarith only [hForm z hz]
    have hlForm := hbForm l ⟨hl.1.1.1, hlx.le.trans hb.le⟩
    have hrForm := hbForm r ⟨ha.le.trans hxr.le, hr.1.1.2⟩
    have hxForm := hbForm x ⟨ha.le, hb.le⟩
    rw [hcl] at hlForm
    rw [hcr] at hrForm
    change C x = twoFootAction H h x l r w
    rw [twoFootAction_eq_lifted hbar, hlForm, hrForm]
    nlinarith only [hxForm, congrArg (fun z : ℝ => z * liftedChordSlope H h a b) hbar]

end KS.Stability
