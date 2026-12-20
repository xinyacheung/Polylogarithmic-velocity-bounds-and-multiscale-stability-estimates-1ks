import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KS.Stability

/-- Two-point action for the convex minorant of the height plus the quadratic lift. -/
noncomputable def twoFootAction (H : ℝ → ℝ) (h x l r w : ℝ) : ℝ :=
  (1 - w) * H l + w * H r + ((1 - w) * (l - x) ^ 2 + w * (r - x) ^ 2) / (2 * h)

def twoFootActions (H : ℝ → ℝ) (h x : ℝ) : Set ℝ :=
  {b | ∃ l r w : ℝ, l ≤ x ∧ x ≤ r ∧ 0 ≤ w ∧ w ≤ 1 ∧
    x = (1 - w) * l + w * r ∧ b = twoFootAction H h x l r w}

noncomputable def twoFootEnvelope (H : ℝ → ℝ) (h x : ℝ) : ℝ :=
  sInf (twoFootActions H h x)

private theorem twoFoot_self_mem (H : ℝ → ℝ) (h x : ℝ) :
    H x ∈ twoFootActions H h x := by
  exact ⟨x, x, 0, le_rfl, le_rfl, le_rfl, zero_le_one, by ring,
    by simp [twoFootAction]⟩

private theorem twoFoot_action_lower {H : ℝ → ℝ} {h L x l r w : ℝ} (hh : 0 < h)
    (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    H x - h * L ^ 2 / 2 ≤ twoFootAction H h x l r w := by
  have hpoint (y : ℝ) : H x - h * L ^ 2 / 2 ≤ H y + (y - x) ^ 2 / (2 * h) := by
    have hdiff : H x - H y ≤ L * |y - x| := by
      simpa only [abs_sub_comm x y] using (le_abs_self (H x - H y)).trans (hLip x y)
    have hsquare : 0 ≤ (|y - x| - h * L) ^ 2 := sq_nonneg _
    have h2h : 0 < 2 * h := by positivity
    have hquad : L * |y - x| - h * L ^ 2 / 2 ≤ (y - x) ^ 2 / (2 * h) := by
      apply (le_div_iff₀ h2h).2
      have hab := sq_abs (y - x)
      -- Expand the square before using the absolute value identity.
      nlinarith only [hsquare, hab]
    linarith only [hdiff, hquad]
  have hl := mul_le_mul_of_nonneg_left (hpoint l) (sub_nonneg.mpr hw₁)
  have hr := mul_le_mul_of_nonneg_left (hpoint r) hw₀
  calc
    _ = (1 - w) * (H x - h * L ^ 2 / 2) + w * (H x - h * L ^ 2 / 2) := by ring
    _ ≤ (1 - w) * (H l + (l - x) ^ 2 / (2 * h)) +
        w * (H r + (r - x) ^ 2 / (2 * h)) := add_le_add hl hr
    _ = twoFootAction H h x l r w := by unfold twoFootAction; ring

private theorem twoFoot_bddBelow {H : ℝ → ℝ} {h L x : ℝ} (hh : 0 < h)
    (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|) :
    BddBelow (twoFootActions H h x) := by
  refine ⟨H x - h * L ^ 2 / 2, ?_⟩
  rintro b ⟨l, r, w, _, _, hw₀, hw₁, _, rfl⟩
  exact twoFoot_action_lower hh hLip hw₀ hw₁

theorem twoFootEnvelope_gap_bound {H : ℝ → ℝ} {h L : ℝ} (hh : 0 < h)
    (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|) (x : ℝ) :
    0 ≤ H x - twoFootEnvelope H h x ∧ H x - twoFootEnvelope H h x ≤ h * L ^ 2 / 2 := by
  have hUpper := csInf_le (twoFoot_bddBelow (x := x) hh hLip) (twoFoot_self_mem H h x)
  have hLower : H x - h * L ^ 2 / 2 ≤ twoFootEnvelope H h x := by
    apply le_csInf ⟨H x, twoFoot_self_mem H h x⟩
    rintro b ⟨l, r, w, _, _, hw₀, hw₁, _, rfl⟩
    exact twoFoot_action_lower hh hLip hw₀ hw₁
  exact ⟨sub_nonneg.mpr hUpper, by linarith only [hLower]⟩

theorem twoFootEnvelope_le_action {H : ℝ → ℝ} {h L x l r w : ℝ} (hh : 0 < h)
    (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|) (hlx : l ≤ x) (hxr : x ≤ r)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hx : x = (1 - w) * l + w * r) :
    twoFootEnvelope H h x ≤ twoFootAction H h x l r w :=
  csInf_le (twoFoot_bddBelow hh hLip) ⟨l, r, w, hlx, hxr, hw₀, hw₁, hx, rfl⟩

/-- Differentiating at an attained two-foot minimum uses the frozen feet as a competitor. -/
theorem twoFootEnvelope_time_derivative {H : ℝ → ℝ → ℝ} {h L t x l r w c hL hR : ℝ}
    (hh : 0 < h) (hLip : ∀ᶠ s in nhds t, ∀ y z, |H s y - H s z| ≤ L * |y - z|)
    (hlx : l ≤ x) (hxr : x ≤ r) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (hx : x = (1 - w) * l + w * r)
    (hatt : twoFootEnvelope (H t) h x = twoFootAction (H t) h x l r w)
    (hc : HasDerivAt (fun s => twoFootEnvelope (H s) h x) c t)
    (hleft : HasDerivAt (fun s => H s l) hL t)
    (hright : HasDerivAt (fun s => H s r) hR t) :
    c = (1 - w) * hL + w * hR := by
  let F := fun s => twoFootAction (H s) h x l r w - twoFootEnvelope (H s) h x
  have hmin : IsLocalMin F t := by
    filter_upwards [hLip] with s hLipS
    have hs := twoFootEnvelope_le_action hh hLipS hlx hxr hw₀ hw₁ hx
    change twoFootAction (H t) h x l r w - twoFootEnvelope (H t) h x ≤
      twoFootAction (H s) h x l r w - twoFootEnvelope (H s) h x
    linarith only [hatt, hs]
  have hder : HasDerivAt F ((1 - w) * hL + w * hR - c) t :=
    (((hleft.const_mul (1 - w)).add (hright.const_mul w)).add_const _).sub hc
  linarith only [hmin.hasDerivAt_eq_zero hder]

noncomputable def liftedChordSlope (H : ℝ → ℝ) (h l r : ℝ) : ℝ :=
  ((H r + r ^ 2 / (2 * h)) - (H l + l ^ 2 / (2 * h))) / (r - l)

theorem twoFoot_canonical_action_eq {H : ℝ → ℝ} {h l r y : ℝ}
    (hh : 0 < h) (hlr : l < r) :
    twoFootAction H h y l r ((y - l) / (r - l)) =
      H l + l ^ 2 / (2 * h) + (y - l) * liftedChordSlope H h l r - y ^ 2 / (2 * h) := by
  unfold twoFootAction liftedChordSlope
  field_simp [ne_of_gt hh, ne_of_gt (sub_pos.mpr hlr)]
  ring

theorem twoFoot_canonical_envelope_le {H : ℝ → ℝ} {h L l r y : ℝ}
    (hh : 0 < h) (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|)
    (hlr : l < r) (hly : l ≤ y) (hyr : y ≤ r) :
    twoFootEnvelope H h y ≤ twoFootAction H h y l r ((y - l) / (r - l)) := by
  have hp : 0 < r - l := sub_pos.mpr hlr
  refine twoFootEnvelope_le_action hh hLip hly hyr
    (div_nonneg (sub_nonneg.mpr hly) hp.le) ((div_le_one hp).2 (by linarith)) ?_
  field_simp [hp.ne']
  ring

theorem hasDerivAt_quadratic_lift (h x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 / (2 * h)) (x / h) x := by
  have hcoef : (2 * x) / (2 * h) = x / h := by ring
  simpa only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one, hcoef] using
    (((hasDerivAt_id x).pow 2).div_const (2 * h))

theorem twoFootEnvelope_space_derivative {H : ℝ → ℝ} {h L x l r p : ℝ}
    (hh : 0 < h) (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|)
    (hl : l < x) (hr : x < r)
    (hatt : twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l)))
    (hp : HasDerivAt (twoFootEnvelope H h) p x) :
    p = ((H r + r ^ 2 / (2 * h)) - (H l + l ^ 2 / (2 * h))) / (r - l) - x / h := by
  let b := liftedChordSlope H h l r
  let Q := fun y => H l + l ^ 2 / (2 * h) + (y - l) * b - y ^ 2 / (2 * h)
  have heq : twoFootEnvelope H h x = Q x :=
    hatt.trans (twoFoot_canonical_action_eq hh (hl.trans hr))
  have hmin : IsLocalMin (fun y => Q y - twoFootEnvelope H h y) x := by
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    have hle := (twoFoot_canonical_envelope_le hh hLip (hl.trans hr) hy.1.le hy.2.le).trans_eq
      (twoFoot_canonical_action_eq hh (hl.trans hr))
    change twoFootEnvelope H h y ≤ Q y at hle
    linarith only [heq, hle]
  have hQ : HasDerivAt Q (b - x / h) x := by
    change HasDerivAt (fun y : ℝ => H l + l ^ 2 / (2 * h) + (y - l) * b - y ^ 2 / (2 * h))
      (b - x / h) x
    have hraw := ((((hasDerivAt_id x).sub_const l).mul_const b).const_add
        (H l + l ^ 2 / (2 * h))).sub (hasDerivAt_quadratic_lift h x)
    simp only [one_mul] at hraw
    exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hz := hmin.hasDerivAt_eq_zero (hQ.sub hp)
  change p = b - x / h
  linarith only [hz]

theorem twoFootAction_eq_lifted {H : ℝ → ℝ} {h x l r w : ℝ}
    (hx : x = (1 - w) * l + w * r) :
    twoFootAction H h x l r w =
      (1 - w) * (H l + l ^ 2 / (2 * h)) + w * (H r + r ^ 2 / (2 * h)) - x ^ 2 / (2 * h) := by
  unfold twoFootAction
  rw [show (1 - w) * (l - x) ^ 2 + w * (r - x) ^ 2 =
    (1 - w) * l ^ 2 + w * r ^ 2 - x ^ 2 by
      nlinarith only [congrArg (fun z : ℝ => x * z) hx]]
  ring

/-- A minimizing chord of the lifted height is a supporting line on the entire real line. -/
theorem twoFootEnvelope_lifted_support {H : ℝ → ℝ} {h L x l r : ℝ}
    (hh : 0 < h) (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|)
    (hl : l < x) (hr : x < r)
    (hatt : twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l))) :
    ∀ y, H l + l ^ 2 / (2 * h) + (y - l) * liftedChordSlope H h l r ≤ H y + y ^ 2 / (2 * h) := by
  let B := liftedChordSlope H h l r
  let Q := fun y => H y + y ^ 2 / (2 * h)
  let line := fun y => Q l + (y - l) * B
  have hlr := hl.trans hr
  have hll : line l = Q l := by simp [line]
  have hrr : line r = Q r := by
    dsimp [line, Q, B, liftedChordSlope]
    field_simp [ne_of_gt hh, ne_of_gt (sub_pos.mpr hlr)]
    ring
  have hxline : twoFootEnvelope H h x = line x - x ^ 2 / (2 * h) :=
    hatt.trans (twoFoot_canonical_action_eq hh hlr)
  have bary (a b : ℝ) (hab : a < b) :
      x = (1 - (x - a) / (b - a)) * a + ((x - a) / (b - a)) * b := by
    field_simp [ne_of_gt (sub_pos.mpr hab)]
    ring
  have hcomb (a b w : ℝ) (hb : x = (1 - w) * a + w * b) :
      line x = (1 - w) * line a + w * line b := by
    dsimp [line]
    nlinarith only [congrArg (fun z : ℝ => z * B) hb]
  have hleft (y : ℝ) (hy : y < x) : line y ≤ Q y := by
    have hyr := hy.trans hr
    let w := (x - y) / (r - y)
    have hx := bary y r hyr
    have hact := twoFoot_canonical_envelope_le hh hLip hyr hy.le hr.le
    rw [hxline, twoFootAction_eq_lifted hx] at hact
    have hmix := hcomb y r w hx
    rw [hrr] at hmix
    have hw : 0 < 1 - w :=
      sub_pos.mpr ((div_lt_one (sub_pos.mpr hyr)).2 (by linarith only [hr]))
    have hdiff : (1 - w) * (line y - Q y) ≤ 0 := by
      change line x - x ^ 2 / (2 * h) ≤ (1 - w) * Q y + w * Q r - x ^ 2 / (2 * h) at hact
      nlinarith only [hact, hmix]
    by_contra! hn
    exact (not_lt_of_ge hdiff) (mul_pos hw (sub_pos.mpr hn))
  have hright (y : ℝ) (hy : x < y) : line y ≤ Q y := by
    have hly := hl.trans hy
    let w := (x - l) / (y - l)
    have hx := bary l y hly
    have hact := twoFoot_canonical_envelope_le hh hLip hly hl.le hy.le
    rw [hxline, twoFootAction_eq_lifted hx] at hact
    have hmix := hcomb l y w hx
    rw [hll] at hmix
    have hw : 0 < w := div_pos (sub_pos.mpr hl) (sub_pos.mpr hly)
    have hdiff : w * (line y - Q y) ≤ 0 := by
      change line x - x ^ 2 / (2 * h) ≤ (1 - w) * Q l + w * Q y - x ^ 2 / (2 * h) at hact
      nlinarith only [hact, hmix]
    by_contra! hn
    exact (not_lt_of_ge hdiff) (mul_pos hw (sub_pos.mpr hn))
  intro y
  rcases lt_trichotomy y x with hy | rfl | hy
  · exact hleft y hy
  · change line y ≤ Q y
    have hbound := (twoFootEnvelope_gap_bound hh hLip y).1
    dsimp [Q]
    linarith only [hxline, hbound]
  · exact hright y hy

/-- Both interior feet are tangent to the lifted minimizing chord. -/
theorem twoFootEnvelope_foot_tangents {H : ℝ → ℝ} {h L x l r uL uR : ℝ}
    (hh : 0 < h) (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|)
    (hl : l < x) (hr : x < r)
    (hatt : twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l)))
    (hL : HasDerivAt H uL l) (hR : HasDerivAt H uR r) :
    uL + l / h = liftedChordSlope H h l r ∧ uR + r / h = liftedChordSlope H h l r := by
  let B := liftedChordSlope H h l r
  let Q := fun y => H y + y ^ 2 / (2 * h)
  let line := fun y => Q l + (y - l) * B
  have hll : line l = Q l := by simp [line]
  have hrr : line r = Q r := by
    dsimp [line, Q, B, liftedChordSlope]
    field_simp [ne_of_gt hh, ne_of_gt (sub_pos.mpr (hl.trans hr))]
    ring
  have hsupport : ∀ y, line y ≤ Q y := twoFootEnvelope_lifted_support hh hLip hl hr hatt
  have hline (y : ℝ) : HasDerivAt line B y := by
    change HasDerivAt (fun z : ℝ => Q l + (z - l) * B) B y
    simpa only [id_eq, one_mul] using (((hasDerivAt_id y).sub_const l).mul_const B).const_add (Q l)
  have hQ (y u : ℝ) (hu : HasDerivAt H u y) : HasDerivAt Q (u + y / h) y :=
    hu.add (hasDerivAt_quadratic_lift h y)
  have hminL : IsLocalMin (fun y => Q y - line y) l := by
    apply Filter.Eventually.of_forall
    intro y
    linarith only [hll, hsupport y]
  have hminR : IsLocalMin (fun y => Q y - line y) r := by
    apply Filter.Eventually.of_forall
    intro y
    linarith only [hrr, hsupport y]
  change uL + l / h = B ∧ uR + r / h = B
  exact ⟨sub_eq_zero.mp (hminL.hasDerivAt_eq_zero ((hQ l uL hL).sub (hline l))),
    sub_eq_zero.mp (hminR.hasDerivAt_eq_zero ((hQ r uR hR).sub (hline r)))⟩

/-- At a differentiable, attained interior chord, the actual height law gives the material law.
The two time derivatives of the height fields are evaluated at fixed spatial points. -/
theorem twoFootEnvelope_material_identity {H : ℝ → ℝ → ℝ} {U e : ℝ → ℝ}
    {h L t x l r c p : ℝ}
    (hh : 0 < h) (hLip : ∀ᶠ s in nhds t, ∀ y z, |H s y - H s z| ≤ L * |y - z|)
    (hl : l < x) (hr : x < r)
    (hatt : twoFootEnvelope (H t) h x = twoFootAction (H t) h x l r ((x - l) / (r - l)))
    (hc : HasDerivAt (fun s => twoFootEnvelope (H s) h x) c t)
    (hp : HasDerivAt (twoFootEnvelope (H t) h) p x)
    (hH : ∀ y, HasDerivAt (fun s => H s y) (e y - U y ^ 2 / 2) t)
    (hX : ∀ y, HasDerivAt (H t) (U y) y) :
    let w := (x - l) / (r - l)
    let e_c := (1 - w) * e l + w * e r
    let dt := e x - U x ^ 2 / 2 - c
    let dx := U x - p
    HasDerivAt (fun s => H s x - twoFootEnvelope (H s) h x) dt t ∧
      HasDerivAt (fun y => H t y - twoFootEnvelope (H t) h y) dx x ∧
      dt + U x * dx =
        e x - e_c + (x - l) * (r - x) / (2 * h ^ 2) + (U x - p) ^ 2 / 2 := by
  dsimp only
  let w := (x - l) / (r - l)
  have hrl : 0 < r - l := sub_pos.mpr (hl.trans hr)
  have hw₀ : 0 ≤ w := (div_pos (sub_pos.mpr hl) hrl).le
  have hw₁ : w ≤ 1 := (div_le_one hrl).2 (by linarith only [hr])
  have hx : x = (1 - w) * l + w * r := by
    dsimp [w]
    field_simp [hrl.ne']
    ring
  have ht := twoFootEnvelope_time_derivative hh hLip hl.le hr.le hw₀ hw₁ hx hatt hc
    (hH l) (hH r)
  have hsp := twoFootEnvelope_space_derivative hh hLip.self_of_nhds hl hr hatt hp
  change p = liftedChordSlope (H t) h l r - x / h at hsp
  obtain ⟨htanL, htanR⟩ :=
    twoFootEnvelope_foot_tangents hh hLip.self_of_nhds hl hr hatt (hX l) (hX r)
  have huL : U l = p + (x - l) / h := by
    rw [sub_div]
    linarith only [htanL, hsp]
  have huR : U r = p + (x - r) / h := by
    rw [sub_div]
    linarith only [htanR, hsp]
  have hvariance :
      (1 - w) * U l ^ 2 + w * U r ^ 2 = p ^ 2 + (x - l) * (r - x) / h ^ 2 := by
    rw [huL, huR]
    dsimp [w]
    field_simp [hrl.ne', hh.ne']
    ring
  refine ⟨(hH x).sub hc, (hX x).sub hp, ?_⟩
  change e x - U x ^ 2 / 2 - c + U x * (U x - p) =
    e x - ((1 - w) * e l + w * e r) + (x - l) * (r - x) / (2 * h ^ 2) + (U x - p) ^ 2 / 2
  rw [show (x - l) * (r - x) / (2 * h ^ 2) = ((x - l) * (r - x) / h ^ 2) / 2 by ring]
  nlinarith only [ht, hvariance]

end KS.Stability
