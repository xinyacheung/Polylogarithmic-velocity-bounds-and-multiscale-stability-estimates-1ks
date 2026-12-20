import KS.Stability.Estimates.TwoFootAttainment
import Mathlib.Analysis.BoundedVariation

open Set MeasureTheory

namespace KS.Stability

private theorem twoFootEnvelope_bounded_feet {H : ℝ → ℝ} {h L x : ℝ} (hh : 0 < h)
    (hLip : ∀ y z, |H y - H z| ≤ L * |y - z|) :
    ∃ l r w : ℝ, l ∈ Icc (x - 4 * h * L) x ∧ r ∈ Icc x (x + 4 * h * L) ∧
      0 ≤ w ∧ w ≤ 1 ∧ x = (1 - w) * l + w * r ∧
      twoFootEnvelope H h x = twoFootAction H h x l r w := by
  have hL : 0 ≤ L := by
    have h := (abs_nonneg (H 1 - H 0)).trans (hLip 1 0)
    norm_num at h
    exact h
  have hgap := (twoFootEnvelope_gap_bound hh hLip x).1
  rcases lt_or_eq_of_le (sub_nonneg.mp hgap) with hlt | heq
  · obtain ⟨l, r, hl, hr, he⟩ := twoFootEnvelope_interior_feet hh hLip hlt
    have hp : 0 < r - l := sub_pos.mpr (hl.trans hr)
    let w := (x - l) / (r - l)
    have hw₀ : 0 ≤ w := (div_pos (sub_pos.mpr hl) hp).le
    have hw₁ : w ≤ 1 := (div_le_one hp).2 (by linarith only [hr])
    have hbar : x = (1 - w) * l + w * r := by
      dsimp [w]
      field_simp [hp.ne']
      ring
    have hspan : r - l < 4 * h * L := by
      by_contra! hn
      have hcoef : 0 ≤ 1 / (2 * h) - 2 * L / (r - l) := by
        apply sub_nonneg.mpr
        apply (div_le_div_iff₀ hp (by positivity : 0 < 2 * h)).2
        nlinarith only [hn]
      have hpos := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)) hcoef
      have hbound := twoFootAction_span_bound hh hLip hl.le hr.le (hl.trans hr) hw₀ hw₁ hbar
      change twoFootEnvelope H h x = twoFootAction H h x l r w at he
      linarith only [he, hbound, hpos, hlt]
    exact ⟨l, r, w, ⟨by linarith only [hspan, hr], hl.le⟩,
      ⟨hr.le, by linarith only [hspan, hl]⟩, hw₀, hw₁, hbar, he⟩
  · have hB : 0 ≤ 4 * h * L := by positivity
    exact ⟨x, x, 0, ⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩, le_rfl, zero_le_one,
      by ring, heq.trans (by simp [twoFootAction])⟩

/-- Uniform time Lipschitz control of the height on the common foot box passes to the envelope. -/
theorem twoFootEnvelope_lipschitzOn_time {H : ℝ → ℝ → ℝ} {h L x : ℝ} {K : NNReal} {I : Set ℝ}
    (hh : 0 < h)
    (hLip : ∀ s ∈ I, ∀ y z, |H s y - H s z| ≤ L * |y - z|)
    (hTime : ∀ y ∈ Icc (x - 4 * h * L) (x + 4 * h * L),
      LipschitzOnWith K (fun s => H s y) I) :
    LipschitzOnWith K (fun s => twoFootEnvelope (H s) h x) I := by
  have hone (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
      twoFootEnvelope (H s) h x - twoFootEnvelope (H t) h x ≤ (K : ℝ) * |s - t| := by
    obtain ⟨l, r, w, hl, hr, hw₀, hw₁, hbar, he⟩ :=
      twoFootEnvelope_bounded_feet (x := x) hh (hLip t ht)
    have hlT := (hTime l ⟨hl.1, hl.2.trans (hr.1.trans hr.2)⟩).dist_le_mul s hs t ht
    have hrT := (hTime r ⟨hl.1.trans (hl.2.trans hr.1), hr.2⟩).dist_le_mul s hs t ht
    rw [Real.dist_eq, Real.dist_eq] at hlT hrT
    have hlC := mul_le_mul_of_nonneg_left ((le_abs_self (H s l - H t l)).trans hlT)
      (sub_nonneg.mpr hw₁)
    have hrC := mul_le_mul_of_nonneg_left ((le_abs_self (H s r - H t r)).trans hrT) hw₀
    have henv := twoFootEnvelope_le_action hh (hLip s hs) hl.2 hr.1 hw₀ hw₁ hbar
    unfold twoFootAction at he henv
    nlinarith only [he, henv, hlC, hrC]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have hrev := hone t ht s hs
  rw [abs_sub_comm t s] at hrev
  exact ⟨by linarith only [hrev], hone s hs t ht⟩

/-- Time differentiability holds almost everywhere for each fixed spatial point. -/
theorem twoFootEnvelope_ae_differentiableAt_time {H : ℝ → ℝ → ℝ} {h L x t₀ t₁ : ℝ} {K : NNReal}
    (hh : 0 < h)
    (hLip : ∀ s ∈ Ioo t₀ t₁, ∀ y z, |H s y - H s z| ≤ L * |y - z|)
    (hTime : ∀ y ∈ Icc (x - 4 * h * L) (x + 4 * h * L),
      LipschitzOnWith K (fun s => H s y) (Ioo t₀ t₁)) :
    ∀ᵐ t : ℝ, t ∈ Ioo t₀ t₁ → DifferentiableAt ℝ (fun s => twoFootEnvelope (H s) h x) t := by
  filter_upwards [(twoFootEnvelope_lipschitzOn_time hh hLip hTime).ae_differentiableWithinAt_of_mem_real]
    with t ht
  intro hmem
  exact (ht hmem).differentiableAt (Ioo_mem_nhds hmem.1 hmem.2)

/-- At each fixed spatial point the material identity holds at almost every time in the open
interval at which the gap is strict. -/
theorem twoFootEnvelope_ae_material_at_fixed_x {H U e : ℝ → ℝ → ℝ}
    {h L x t₀ t₁ : ℝ} {K : NNReal} (hh : 0 < h)
    (hLip : ∀ s ∈ Ioo t₀ t₁, ∀ y z, |H s y - H s z| ≤ L * |y - z|)
    (hTime : ∀ y ∈ Icc (x - 4 * h * L) (x + 4 * h * L),
      LipschitzOnWith K (fun s => H s y) (Ioo t₀ t₁))
    (hH : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => H s y) (e t y - U t y ^ 2 / 2) t)
    (hX : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (H t) (U t y) y) :
    ∀ᵐ t : ℝ, t ∈ Ioo t₀ t₁ → twoFootEnvelope (H t) h x < H t x →
      ∃ l r : ℝ, l < x ∧ x < r ∧
        twoFootEnvelope (H t) h x = twoFootAction (H t) h x l r ((x - l) / (r - l)) ∧
        let w := (x - l) / (r - l)
        let p := liftedChordSlope (H t) h l r - x / h
        let e_c := (1 - w) * e t l + w * e t r
        let dt := e t x - U t x ^ 2 / 2 - deriv (fun s => twoFootEnvelope (H s) h x) t
        let dx := U t x - p
        HasDerivAt (fun s => H s x - twoFootEnvelope (H s) h x) dt t ∧
          HasDerivAt (fun y => H t y - twoFootEnvelope (H t) h y) dx x ∧
          dt + U t x * dx =
            e t x - e_c + (x - l) * (r - x) / (2 * h ^ 2) + (U t x - p) ^ 2 / 2 := by
  filter_upwards [twoFootEnvelope_ae_differentiableAt_time hh hLip hTime] with t ht
  intro hmem hgap
  have hlocal : ∀ᶠ s in nhds t, ∀ y z, |H s y - H s z| ≤ L * |y - z| :=
    by filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with s hs using hLip s hs
  exact twoFootEnvelope_material_of_strict_gap hh hlocal hgap (ht hmem) (hH t hmem) (hX t hmem)

end KS.Stability
