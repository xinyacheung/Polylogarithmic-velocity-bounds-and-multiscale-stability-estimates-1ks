import KS.Stability.Estimates.GapSpacetime
import KS.Stability.FiniteIntervals.LocalEnvelopeLock

open Set
open scoped NNReal

namespace KS.Stability

/-- Nearest contacts exist using only Lipschitz regularity. This
avoids any differentiability obligation at artificial clipping walls. -/
theorem twoFootEnvelope_gap_component_feet_of_lipschitz {H : ℝ → ℝ} {h L x : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|)
    (hgap : twoFootEnvelope H h x < H x) :
    ∃ l r : ℝ, l < x ∧ x < r ∧ twoFootEnvelope H h l = H l ∧ twoFootEnvelope H h r = H r ∧
      (∀ y ∈ Ioo l r, twoFootEnvelope H h y < H y) ∧
      twoFootEnvelope H h x = twoFootAction H h x l r ((x - l) / (r - l)) := by
  let C := twoFootEnvelope H h
  obtain ⟨a, b, ha, hb, hatt⟩ := twoFootEnvelope_interior_feet hh hLip hgap
  have hForm := twoFootEnvelope_eq_on_chord hh hLip ha hb hatt
  have ab := ha.trans hb
  have hSame (y : ℝ) (hy : y ∈ Icc a b) :
      C y = twoFootAction H h y a b ((y-a)/(b-a)) :=
    (hForm y hy).trans (twoFoot_canonical_action_eq hh ab).symm
  have hca : C a = H a := by
    simpa [twoFootAction] using hSame a ⟨le_rfl,ab.le⟩
  have hcb : C b = H b := by
    simpa [twoFootAction,div_self (sub_pos.mpr ab).ne'] using hSame b ⟨ab.le,le_rfl⟩
  let L' : ℝ≥0 := ⟨max L 0,le_max_right _ _⟩
  have hcC : Continuous C := (LipschitzWith.of_dist_le_mul (K := L') (fun u v => by
    rw [Real.dist_eq,Real.dist_eq]
    exact (twoFootEnvelope_space_lipschitz hh hLip u v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))).continuous
  have hcH : Continuous H := (LipschitzWith.of_dist_le_mul (K := L') (fun u v => by
    rw [Real.dist_eq,Real.dist_eq]
    exact (hLip u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))).continuous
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
