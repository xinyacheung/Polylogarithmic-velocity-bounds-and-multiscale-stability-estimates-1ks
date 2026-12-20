import KS.Stability.FiniteIntervals.LocalDeepGeometry
import KS.Stability.Estimates.EnvelopeSpatialSlope

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- Attained strict-gap chord length for a merely Lipschitz height. -/
theorem twoFootEnvelope_strict_chord_span {H : ℝ → ℝ} {h L x l r : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a-H b| ≤ L*|a-b|)
    (hl : l < x) (hr : x < r) (hGap : twoFootEnvelope H h x < H x)
    (hatt : twoFootEnvelope H h x = twoFootAction H h x l r ((x-l)/(r-l))) :
    r-l < 4*h*L := by
  let w := (x-l)/(r-l)
  have hlr : 0 < r-l := sub_pos.mpr (hl.trans hr)
  have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) hlr.le
  have hw₁ : w ≤ 1 := (div_le_one hlr).2 (by linarith only [hr])
  have hbar : x = (1-w)*l+w*r := by dsimp [w]; field_simp [hlr.ne']; ring
  by_contra! hWide
  have H := twoFootAction_span_bound hh hLip hl.le hr.le (hl.trans hr) hw₀ hw₁ hbar
  have hCoef : 0 ≤ 1/(2*h)-2*L/(r-l) := by
    apply sub_nonneg.mpr
    exact (div_le_div_iff₀ hlr (by positivity)).2 (by nlinarith only [hWide])
  have hPr := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)) hCoef
  rw [←hatt] at H
  exact False.elim (not_le_of_gt hGap (by linarith only [hPr,H]))

/-- Both contact and noncontact positions in the buffered domain have
a true finite-envelope slope. Its spatial Lipschitz bound needs only
the original height slope inside the original finite interval. -/
theorem finiteTwoFoot_local_slope_lipschitz {H U : ℝ → ℝ} {u v h L K : ℝ}
    (huv : u ≤ v) (hh : 0 < h) (hL : 0 ≤ L)
    (hH : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |H x-H y| ≤ L*|x-y|)
    (hU : ∀ y ∈ Ioo u v, HasDerivAt H (U y) y)
    (hUL : ∀ x ∈ Ioo u v, ∀ y ∈ Ioo u v, |U x-U y| ≤ K*|x-y|) :
    let C := twoFootEnvelopeIn H h u v
    let D := Ioo (u+4*h*L) (v-4*h*L)
    (∀ x ∈ D, DifferentiableAt ℝ C x ∧ (C x=H x → deriv C x=U x)) ∧
    ∀ x ∈ D, ∀ y ∈ D, |deriv C x-deriv C y| ≤ max K h⁻¹*|x-y| := by
  dsimp only
  let D := Ioo (u+4*h*L) (v-4*h*L)
  let G := fun x => H (projIcc u v huv x)
  let C := twoFootEnvelope G h
  let q := deriv C
  let B := max K h⁻¹
  have hL' := clipped_height_lipschitz huv hL hH
  have hB : 0 ≤ 4*h*L := by positivity
  have hInside (x : ℝ) (hx : x ∈ D) : x ∈ Ioo u v :=
    ⟨by linarith only [hx.1,hB],by linarith only [hx.2,hB]⟩
  have hG (x : ℝ) (hx : x ∈ Ioo u v) : G x=H x := by
    dsimp only [G]; rw [projIcc_of_mem huv ⟨hx.1.le,hx.2.le⟩]
  have hGu (x : ℝ) (hx : x ∈ Ioo u v) : HasDerivAt G (U x) x :=
    (hU x hx).congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 x, y ∈ Ioo u v from Ioo_mem_nhds hx.1 hx.2).mono fun y hy => hG y hy)
  have hMatch (x : ℝ) (hx : x ∈ D) : twoFootEnvelopeIn H h u v =ᶠ[𝓝 x] C :=
    (show ∀ᶠ y in 𝓝 x, y ∈ D from Ioo_mem_nhds hx.1 hx.2).mono fun y hy =>
      twoFootEnvelopeIn_eq_clipped_of_buffer hh huv hL hH ⟨hy.1.le,hy.2.le⟩
  have hq (x : ℝ) (hx : x ∈ D) : deriv (twoFootEnvelopeIn H h u v) x = q x :=
    Filter.EventuallyEq.deriv_eq (hMatch x hx)
  have hC (x : ℝ) : C x ≤ G x := sub_nonneg.mp (twoFootEnvelope_gap_bound hh hL' x).1
  have hContact (x : ℝ) (hx : x ∈ Ioo u v) (hEq : C x=G x) : HasDerivAt C (U x) x :=
    twoFootEnvelope_contact_hasDerivAt hh hL' hEq (hGu x hx)
  have hpairs (x : ℝ) (hx : x ∈ D) (hGap : C x<G x) :
      ∃ l r p : ℝ, l < x ∧ x < r ∧ l ∈ Ioo u v ∧ r ∈ Ioo u v ∧
        C l=G l ∧ C r=G r ∧ ∀ y ∈ Icc l r, q y=p-y/h := by
    obtain ⟨l,r,hl,hr,hcl,hcr,_,hAtt⟩ := twoFootEnvelope_gap_component_feet_of_lipschitz hh hL' hGap
    have hSpan := twoFootEnvelope_strict_chord_span hh hL' hl hr hGap hAtt
    have hlI : l ∈ Ioo u v :=
      ⟨by linarith only [hx.1,hSpan,hr],hl.trans (hInside x hx).2⟩
    have hrI : r ∈ Ioo u v :=
      ⟨(hInside x hx).1.trans hr,by linarith only [hx.2,hSpan,hl]⟩
    let p := liftedChordSlope G h l r
    obtain ⟨hTl,hTr⟩ := twoFootEnvelope_foot_tangents hh hL' hl hr hAtt (hGu l hlI) (hGu r hrI)
    have hForm := twoFootEnvelope_eq_on_chord hh hL' hl hr hAtt
    refine ⟨l,r,p,hl,hr,hlI,hrI,hcl,hcr,?_⟩
    intro y hy
    rcases eq_or_lt_of_le hy.1 with hly | hly
    · subst y
      exact (hContact l hlI hcl).deriv.trans (by dsimp only [p]; linarith only [hTl])
    rcases eq_or_lt_of_le hy.2 with hyr | hyr
    · subst y
      exact (hContact r hrI hcr).deriv.trans (by dsimp only [p]; linarith only [hTr])
    have hAbs := (hForm y hy).trans (twoFoot_canonical_action_eq (H := G) (y := y) hh (hl.trans hr)).symm
    exact (twoFootEnvelope_hasDerivAt_of_interior_feet hh hL' hly hyr hAbs).deriv
  refine ⟨?_,?_⟩
  · intro x hx
    rcases lt_or_eq_of_le (hC x) with hs | he
    · obtain ⟨l,r,hl,hr,hatt⟩ := twoFootEnvelope_interior_feet hh hL' hs
      have hDiff := (twoFootEnvelope_hasDerivAt_of_interior_feet hh hL' hl hr hatt).differentiableAt
      refine ⟨hDiff.congr_of_eventuallyEq (hMatch x hx),?_⟩
      intro hEq
      exact False.elim (hs.ne (((hMatch x hx).eq_of_nhds.symm.trans hEq).trans (hG x (hInside x hx)).symm))
    · have hDer := hContact x (hInside x hx) he
      exact ⟨(hDer.congr_of_eventuallyEq (hMatch x hx)).differentiableAt,fun _ => (hq x hx).trans hDer.deriv⟩
  have hSame (a b p : ℝ) (hab : a ≤ b) (ha : q a=p-a/h) (hb : q b=p-b/h) :
      |q a-q b| ≤ B*(b-a) := by
    rw [ha,hb,show (p-a/h)-(p-b/h)=(b-a)/h by ring,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hh.le),div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hab)
  have hPair (a b : ℝ) (ha : a ∈ Ioo u v) (hb : b ∈ Ioo u v) (hab : a ≤ b)
      (hc₁ : C a=G a) (hc₂ : C b=G b) : |q a-q b| ≤ B*(b-a) := by
    change |deriv C a-deriv C b| ≤ B*(b-a)
    rw [(hContact a ha hc₁).deriv,(hContact b hb hc₂).deriv]
    have H := hUL a ha b hb
    rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr hab)] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hab))
  have hJoin (a b c : ℝ) (ha : |q a-q b| ≤ B*(b-a)) (hb : |q b-q c| ≤ B*(c-b)) :
      |q a-q c| ≤ B*(c-a) := by
    calc
      _ = |(q a-q b)+(q b-q c)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [ha,hb])
  have hTo (a b : ℝ) (ha : a ∈ Ioo u v) (hb : b ∈ D) (hab : a ≤ b) (hc : C a=G a) :
      |q a-q b| ≤ B*(b-a) := by
    rcases lt_or_eq_of_le (hC b) with hβ | hβ
    · obtain ⟨l,r,p,hl,hr,hlI,_,hcl,_,hF⟩ := hpairs b hb hβ
      by_cases hal : a ≤ l
      · exact hJoin a l b (hPair a l ha hlI hal hc hcl)
          (hSame l b p hl.le (hF l ⟨le_rfl,hl.le.trans hr.le⟩) (hF b ⟨hl.le,hr.le⟩))
      · exact hSame a b p hab (hF a ⟨le_of_not_ge hal,hab.trans hr.le⟩) (hF b ⟨hl.le,hr.le⟩)
    · exact hPair a b ha (hInside b hb) hab hc hβ
  have hOrdered (a b : ℝ) (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
      |q a-q b| ≤ B*(b-a) := by
    rcases lt_or_eq_of_le (hC a) with hα | hα
    · obtain ⟨l,r,p,hl,hr,_,hrI,_,hcr,hF⟩ := hpairs a ha hα
      by_cases hbr : b ≤ r
      · exact hSame a b p hab (hF a ⟨hl.le,hr.le⟩) (hF b ⟨hl.le.trans hab,hbr⟩)
      · exact hJoin a r b (hSame a r p hr.le (hF a ⟨hl.le,hr.le⟩)
          (hF r ⟨hl.le.trans hr.le,le_rfl⟩)) (hTo r b hrI hb (le_of_not_ge hbr) hcr)
    · exact hTo a b (hInside a ha) hb hab hα
  intro x hx y hy
  rw [hq x hx,hq y hy]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hOrdered x y hx hy hxy
  · rw [abs_sub_comm (q x) (q y),abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hOrdered y x hy hx hyx


end KS.Stability
