import KS.Stability.Estimates.TwoFootEnvelope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FunProp

open Set

namespace KS.Stability

private theorem barycentric_weight_eq {x l r w : ℝ} (hlr : l < r)
    (hx : x = (1 - w) * l + w * r) : w = (x - l) / (r - l) := by
  apply (eq_div_iff (sub_pos.mpr hlr).ne').2
  linarith only [hx]

/-- A low-lying chord must have a short span, without dividing by a possibly zero weight. -/
theorem twoFootAction_span_bound {H : ℝ → ℝ} {h L x l r w : ℝ} (hh : 0 < h)
    (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|) (hl : l ≤ x) (hr : x ≤ r)
    (hlr : l < r) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hx : x = (1 - w) * l + w * r) :
    H x + (x - l) * (r - x) * (1 / (2 * h) - 2 * L / (r - l)) ≤
      twoFootAction H h x l r w := by
  have hleft : H x - L * (x - l) ≤ H l := by
    have hhL := (le_abs_self (H x - H l)).trans (hLip x l)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hhL
    linarith only [hhL]
  have hright : H x - L * (r - x) ≤ H r := by
    have hhR := (le_abs_self (H x - H r)).trans (hLip x r)
    rw [abs_sub_comm x r, abs_of_nonneg (sub_nonneg.mpr hr)] at hhR
    linarith only [hhR]
  let J := ((1 - w) * (l - x) ^ 2 + w * (r - x) ^ 2) / (2 * h)
  calc
    _ = (1 - w) * (H x - L * (x - l)) + w * (H x - L * (r - x)) + J := by
      dsimp [J]
      rw [barycentric_weight_eq hlr hx]
      field_simp [hh.ne', (sub_pos.mpr hlr).ne']
      ring
    _ ≤ _ := by
      change _ ≤ (1 - w) * H l + w * H r + J
      exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hw₁))
        (mul_le_mul_of_nonneg_left hright hw₀)) J

/-- The infimum is attained on the compact set of bounded, barycentrically admissible chords. -/
theorem twoFootEnvelope_attains {H : ℝ → ℝ} {h L : ℝ} (hh : 0 < h)
    (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|) (x : ℝ) :
    ∃ l r w : ℝ, l ≤ x ∧ x ≤ r ∧ 0 ≤ w ∧ w ≤ 1 ∧
      x = (1 - w) * l + w * r ∧ twoFootEnvelope H h x = twoFootAction H h x l r w := by
  have hL : 0 ≤ L := by
    have h := (abs_nonneg (H 1 - H 0)).trans (hLip 1 0)
    norm_num at h
    exact h
  let B := 4 * h * L
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH : Continuous H := by
    have hK : LipschitzWith (⟨L, hL⟩ : NNReal) H :=
      LipschitzWith.of_dist_le_mul fun y z => by
        rw [Real.dist_eq, Real.dist_eq]
        change |H y - H z| ≤ L * |y - z|
        exact hLip y z
    exact hK.continuous
  let S : Set (ℝ × ℝ × ℝ) := (Icc (x - B) x ×ˢ (Icc x (x + B) ×ˢ Icc 0 1)) ∩
    {q | x = (1 - q.2.2) * q.1 + q.2.2 * q.2.1}
  let f : ℝ × ℝ × ℝ → ℝ := fun q => twoFootAction H h x q.1 q.2.1 q.2.2
  have hcompact : IsCompact S := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    exact isClosed_eq continuous_const (by fun_prop)
  have hxS : (x, x, (0 : ℝ)) ∈ S := by
    change ((x - B ≤ x ∧ x ≤ x) ∧ (x ≤ x ∧ x ≤ x + B) ∧ (0 ≤ (0 : ℝ) ∧ 0 ≤ 1)) ∧
      x = (1 - 0) * x + 0 * x
    exact ⟨⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩, le_rfl, zero_le_one⟩, by ring⟩
  have hf : Continuous f := by unfold f twoFootAction; fun_prop
  obtain ⟨⟨l, r, w⟩, hmem, hmin⟩ := hcompact.exists_isMinOn ⟨_, hxS⟩ hf.continuousOn
  obtain ⟨⟨⟨_, hl⟩, ⟨hr, _⟩, hw₀, hw₁⟩, hx⟩ := hmem
  have hbest : twoFootAction H h x l r w ≤ H x := by
    have hhx := hmin hxS
    simpa [f, twoFootAction] using hhx
  have hLower : twoFootAction H h x l r w ≤ twoFootEnvelope H h x := by
    apply le_csInf
    · refine ⟨H x, x, x, 0, le_rfl, le_rfl, le_rfl, zero_le_one, by ring, ?_⟩
      simp [twoFootAction]
    rintro b ⟨l', r', w', hl', hr', hw₀', hw₁', hx', rfl⟩
    by_cases hin : x - B ≤ l' ∧ r' ≤ x + B
    · exact hmin (show (l', r', w') ∈ S from ⟨⟨⟨hin.1, hl'⟩, ⟨hr', hin.2⟩, hw₀', hw₁'⟩, hx'⟩)
    · have hspan : B < r' - l' := by
        by_cases hh' : x - B ≤ l'
        · have hn' : x + B < r' := lt_of_not_ge (fun hrB => hin ⟨hh', hrB⟩)
          linarith only [hl', hn']
        · linarith only [hr', lt_of_not_ge hh']
      have hpos : 0 < r' - l' := hB.trans_lt hspan
      have hn : 0 ≤ 1 / (2 * h) - 2 * L / (r' - l') := by
        apply sub_nonneg.mpr
        apply (div_le_div_iff₀ hpos (by positivity : 0 < 2 * h)).2
        dsimp [B] at hspan
        nlinarith only [hspan]
      have hfac := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hr')) hn
      have hspanbound := twoFootAction_span_bound hh hLip hl' hr' (sub_pos.mp hpos) hw₀' hw₁' hx'
      exact hbest.trans (by linarith only [hfac, hspanbound])
  exact ⟨l, r, w, hl, hr, hw₀, hw₁, hx,
    (twoFootEnvelope_le_action hh hLip hl hr hw₀ hw₁ hx).antisymm hLower⟩

theorem twoFootEnvelope_interior_feet {H : ℝ → ℝ} {h L x : ℝ} (hh : 0 < h)
    (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|) (hgap : twoFootEnvelope H h x < H x) :
    ∃ l r : ℝ, l < x ∧ x < r ∧
      twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l)) := by
  obtain ⟨l, r, w, hl, hr, hw₀, hw₁, hx, hatt⟩ := twoFootEnvelope_attains hh hLip x
  have hspan : l < r := by
    by_contra! hn
    have hxl : l = x := by linarith only [hl, hr, hn]
    have hxr : r = x := by linarith only [hl, hr, hn]
    subst l
    subst r
    rw [hatt] at hgap
    have hzero : twoFootAction H h x x x w = H x := by unfold twoFootAction; ring
    exact (lt_irrefl (H x)) (hzero ▸ hgap)
  rw [barycentric_weight_eq hspan hx] at hatt
  refine ⟨l, r, lt_of_le_of_ne hl ?_, lt_of_le_of_ne hr ?_, hatt⟩
  · intro heq
    subst l
    rw [hatt] at hgap
    simp [twoFootAction] at hgap
  · intro heq
    subst r
    rw [hatt] at hgap
    simp [twoFootAction, div_self (sub_pos.mpr hspan).ne'] at hgap

/-- The supporting line and the same chord give equality on the entire interval between the feet. -/
theorem twoFootEnvelope_eq_on_chord {H : ℝ → ℝ} {h L x l r : ℝ}
    (hh : 0 < h) (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|)
    (hl : l < x) (hr : x < r)
    (hatt : twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l))) :
    ∀ y ∈ Icc l r, twoFootEnvelope H h y =
      H l + l ^ 2 / (2 * h) + (y - l) * liftedChordSlope H h l r - y ^ 2 / (2 * h) := by
  have hsupp := twoFootEnvelope_lifted_support hh hLip hl hr hatt
  intro y hy
  apply le_antisymm
  · exact (twoFoot_canonical_envelope_le hh hLip (hl.trans hr) hy.1 hy.2).trans_eq
      (twoFoot_canonical_action_eq hh (hl.trans hr))
  · apply le_csInf
    · refine ⟨H y, y, y, 0, le_rfl, le_rfl, le_rfl, zero_le_one, by ring, ?_⟩
      simp [twoFootAction]
    rintro z ⟨a, b, w, _, _, hw₀, hw₁, hyB, rfl⟩
    rw [twoFootAction_eq_lifted hyB]
    have hA := mul_le_mul_of_nonneg_left (hsupp a) (sub_nonneg.mpr hw₁)
    have hB := mul_le_mul_of_nonneg_left (hsupp b) hw₀
    have hs := congrArg (fun u : ℝ => u * liftedChordSlope H h l r) hyB
    nlinarith only [hA, hB, hs]

theorem twoFootEnvelope_hasDerivAt_of_interior_feet {H : ℝ → ℝ} {h L x l r : ℝ}
    (hh : 0 < h) (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|)
    (hl : l < x) (hr : x < r)
    (hatt : twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l))) :
    HasDerivAt (twoFootEnvelope H h) (liftedChordSlope H h l r - x / h) x := by
  let p := liftedChordSlope H h l r
  have hraw := ((((hasDerivAt_id x).sub_const l).mul_const p).const_add
    (H l + l ^ 2 / (2 * h))).fun_sub (hasDerivAt_quadratic_lift h x)
  simp only [one_mul] at hraw
  apply hraw.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hl hr] with y hy
  exact twoFootEnvelope_eq_on_chord hh hLip hl hr hatt y ⟨hy.1.le, hy.2.le⟩

/-- A strict gap itself supplies attained interior feet and the spatial derivative.
Only time differentiability of the envelope at the evaluation point is required. -/
theorem twoFootEnvelope_material_of_strict_gap {H : ℝ → ℝ → ℝ} {U e : ℝ → ℝ}
    {h L t x : ℝ} (hh : 0 < h)
    (hLip : ∀ᶠ s in nhds t, ∀ y z, |H s y - H s z| ≤ L * |y - z|)
    (hgap : twoFootEnvelope (H t) h x < H t x)
    (hct : DifferentiableAt ℝ (fun s => twoFootEnvelope (H s) h x) t)
    (hH : ∀ y, HasDerivAt (fun s => H s y) (e y - U y ^ 2 / 2) t)
    (hX : ∀ y, HasDerivAt (H t) (U y) y) :
    ∃ l r : ℝ, l < x ∧ x < r ∧
      twoFootEnvelope (H t) h x = twoFootAction (H t) h x l r ((x - l) / (r - l)) ∧
      let w := (x - l) / (r - l)
      let p := liftedChordSlope (H t) h l r - x / h
      let e_c := (1 - w) * e l + w * e r
      let dt := e x - U x ^ 2 / 2 - deriv (fun s => twoFootEnvelope (H s) h x) t
      let dx := U x - p
      HasDerivAt (fun s => H s x - twoFootEnvelope (H s) h x) dt t ∧
        HasDerivAt (fun y => H t y - twoFootEnvelope (H t) h y) dx x ∧
        dt + U x * dx =
          e x - e_c + (x - l) * (r - x) / (2 * h ^ 2) + (U x - p) ^ 2 / 2 := by
  obtain ⟨l, r, hl, hr, hatt⟩ := twoFootEnvelope_interior_feet hh hLip.self_of_nhds hgap
  have hp := twoFootEnvelope_hasDerivAt_of_interior_feet hh hLip.self_of_nhds hl hr hatt
  exact ⟨l, r, hl, hr, hatt,
    twoFootEnvelope_material_identity hh hLip hl hr hatt hct.hasDerivAt hp hH hX⟩

end KS.Stability
