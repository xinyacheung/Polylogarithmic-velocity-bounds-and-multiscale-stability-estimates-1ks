import KS.Stability.Estimates.TwoFootAttainment
import Mathlib.Topology.MetricSpace.Lipschitz

open Set
open scoped NNReal

namespace KS.Stability

/-- Two-foot action using only the actual height inside the available
interval. The restriction is spatial at each fixed time. -/
def twoFootActionsIn (H : ℝ → ℝ) (h u v x : ℝ) : Set ℝ :=
  {z | ∃ l r w : ℝ, u ≤ l ∧ l ≤ x ∧ x ≤ r ∧ r ≤ v ∧
    0 ≤ w ∧ w ≤ 1 ∧ x = (1-w)*l+w*r ∧ z = twoFootAction H h x l r w}

noncomputable def twoFootEnvelopeIn (H : ℝ → ℝ) (h u v x : ℝ) : ℝ :=
  sInf (twoFootActionsIn H h u v x)

theorem clipped_height_lipschitz {H : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L)
    (hH : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |H x-H y| ≤ L*|x-y|) :
    ∀ x y, |H (projIcc a b hab x)-H (projIcc a b hab y)| ≤ L*|x-y| := by
  intro x y
  have hp := (LipschitzWith.projIcc hab).dist_le_mul x y
  simp only [NNReal.coe_one,one_mul,Subtype.dist_eq,Real.dist_eq] at hp
  exact (hH _ (projIcc a b hab x).property _ (projIcc a b hab y).property).trans
    (mul_le_mul_of_nonneg_left hp hL)

/-- The clipped function can be used to calculate the envelope without
ever using an exterior value of the PDE. For a receiving point away
from the two side boundaries, the minimizing feet, including those of
every strictly positive gap, lie in the actual comparison interval. -/
theorem twoFootEnvelopeIn_eq_clipped_of_buffer {H : ℝ → ℝ} {h a b x L : ℝ}
    (hh : 0 < h) (hab : a ≤ b) (hL : 0 ≤ L)
    (hH : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |H y-H z| ≤ L*|y-z|)
    (hx : x ∈ Icc (a+4*h*L) (b-4*h*L)) :
    twoFootEnvelopeIn H h a b x = twoFootEnvelope (fun y => H (projIcc a b hab y)) h x := by
  let G := fun y => H (projIcc a b hab y)
  have hG (y z : ℝ) : |G y-G z| ≤ L*|y-z| := clipped_height_lipschitz hab hL hH y z
  have hB : 0 ≤ 4*h*L := by positivity
  have hxI : x ∈ Icc a b := ⟨by linarith only [hx.1,hB],by linarith only [hx.2,hB]⟩
  have hEq (y : ℝ) (hy : y ∈ Icc a b) : G y = H y := by unfold G; rw [projIcc_of_mem hab hy]
  have hself : H x ∈ twoFootActionsIn H h a b x := by
    refine ⟨x,x,0,hxI.1,le_rfl,le_rfl,hxI.2,le_rfl,zero_le_one,by ring,?_⟩
    simp [twoFootAction]
  have hPts : ∀ z ∈ twoFootActionsIn H h a b x, twoFootEnvelope G h x ≤ z := by
    rintro z ⟨l,r,w,haL,hl,hr,hbr,hw₀,hw₁,hbar,rfl⟩
    have eL := hEq l ⟨haL,hl.trans (hr.trans hbr)⟩
    have eR := hEq r ⟨haL.trans (hl.trans hr),hbr⟩
    simpa only [twoFootAction,eL,eR] using
      twoFootEnvelope_le_action hh hG hl hr hw₀ hw₁ hbar
  have hLow : twoFootEnvelope G h x ≤ twoFootEnvelopeIn H h a b x :=
    le_csInf ⟨H x,hself⟩ hPts
  have hBd : BddBelow (twoFootActionsIn H h a b x) := ⟨twoFootEnvelope G h x,hPts⟩
  apply le_antisymm _ hLow
  have hN := sub_nonneg.mp (twoFootEnvelope_gap_bound hh hG x).1
  rcases lt_or_eq_of_le hN with hp|hp
  · obtain ⟨l,r,hl,hr,hatt⟩ := twoFootEnvelope_interior_feet hh hG hp
    have hrl : 0 < r-l := sub_pos.mpr (hl.trans hr)
    let w := (x-l)/(r-l)
    have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) hrl.le
    have hw₁ : w ≤ 1 := (div_le_one hrl).2 (by linarith only [hr])
    have hbar : x = (1-w)*l+w*r := by dsimp [w]; field_simp [hrl.ne']; ring
    have hSpan : r-l < 4*h*L := by
      by_contra! hWide
      have hB := twoFootAction_span_bound hh hG hl.le hr.le (hl.trans hr) hw₀ hw₁ hbar
      have hCoef : 0 ≤ 1/(2*h)-2*L/(r-l) := by
        apply sub_nonneg.mpr
        exact (div_le_div_iff₀ hrl (by positivity)).2 (by nlinarith only [hWide])
      have hProd := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)) hCoef
      rw [←hatt] at hB
      exact False.elim (not_le_of_gt hp (by linarith only [hProd,hB]))
    have hal : a ≤ l := by linarith only [hx.1,hSpan,hr]
    have hrb : r ≤ b := by linarith only [hx.2,hSpan,hl]
    refine csInf_le hBd ⟨l,r,w,hal,hl.le,hr.le,hrb,hw₀,hw₁,hbar,?_⟩
    have eL := hEq l ⟨hal,hl.le.trans (hr.le.trans hrb)⟩
    have eR := hEq r ⟨hal.trans (hl.le.trans hr.le),hrb⟩
    simpa only [twoFootAction,eL,eR] using hatt
  · rw [hp,hEq x hxI]
    exact csInf_le hBd hself


end KS.Stability
