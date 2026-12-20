import KS.Stability.Estimates.LipschitzGapComponent

open Set

namespace KS.Stability

/-- A receiving point with a strict finite-domain gap has real nearest
feet inside the protected interval. The bound is expressed using the
same opening-length product as the signed material identity. -/
theorem finiteTwoFoot_deep_geometry {H : ℝ → ℝ} {a b h L X x : ℝ}
    (hab : a ≤ b) (hh : 0 < h) (hL : 0 < L) (hX : 0 < X)
    (hH : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |H y-H z| ≤ L*|y-z|)
    (hx : x ∈ Icc (a+4*h*L) (b-4*h*L))
    (hΔ : X ≤ H x-twoFootEnvelopeIn H h a b x) :
    ∃ l r, l ∈ Icc a b ∧ r ∈ Icc a b ∧ l < x ∧ x < r ∧
      twoFootEnvelopeIn H h a b l = H l ∧ twoFootEnvelopeIn H h a b r = H r ∧
      (∀ y ∈ Ioo l r, twoFootEnvelopeIn H h a b y < H y) ∧
      X^2/(8*h^2*L^2) ≤ (x-l)*(r-x)/(2*h^2) := by
  let G := fun y => H (projIcc a b hab y)
  let C := twoFootEnvelope G h
  have hG (y z : ℝ) : |G y-G z| ≤ L*|y-z| := clipped_height_lipschitz hab hL.le hH y z
  have hI : x ∈ Icc a b := ⟨by linarith only [hx.1,mul_nonneg (by positivity : 0 ≤ 4*h) hL.le],
    by linarith only [hx.2,mul_nonneg (by positivity : 0 ≤ 4*h) hL.le]⟩
  have hEq (u : ℝ) (hu : u ∈ Icc a b) : G u = H u := by unfold G; rw [projIcc_of_mem hab hu]
  have hCe : twoFootEnvelopeIn H h a b x = C x :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hh hab hL.le hH hx
  rw [hCe,←hEq x hI] at hΔ
  have hp : C x < G x := sub_pos.mp (hX.trans_le hΔ)
  obtain ⟨l,r,hl,hr,hcl,hcr,hall,hatt⟩ :=
    twoFootEnvelope_gap_component_feet_of_lipschitz hh hG hp
  have hrl : 0 < r-l := sub_pos.mpr (hl.trans hr)
  let w := (x-l)/(r-l)
  have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) hrl.le
  have hw₁ : w ≤ 1 := (div_le_one hrl).2 (by linarith only [hr])
  have hbar : x = (1-w)*l+w*r := by dsimp [w]; field_simp [hrl.ne']; ring
  have hSpan : r-l < 4*h*L := by
    by_contra! hWide
    have H := twoFootAction_span_bound hh hG hl.le hr.le (hl.trans hr) hw₀ hw₁ hbar
    have hCoef : 0 ≤ 1/(2*h)-2*L/(r-l) := by
      apply sub_nonneg.mpr
      exact (div_le_div_iff₀ hrl (by positivity)).2 (by nlinarith only [hWide])
    have hPr := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)) hCoef
    rw [←hatt] at H
    exact False.elim (not_le_of_gt hp (by linarith only [hPr,H]))
  have hLI : l ∈ Icc a b := ⟨by linarith only [hx.1,hSpan,hr],hl.le.trans hI.2⟩
  have hRI : r ∈ Icc a b := ⟨hI.1.trans hr.le,by linarith only [hx.2,hSpan,hl]⟩
  have hForm := twoFootEnvelope_eq_on_chord hh hG hl hr hatt
  have hWhole (y : ℝ) (hy : y ∈ Icc l r) : twoFootEnvelopeIn H h a b y = C y := by
    have hyI : y ∈ Icc a b := ⟨hLI.1.trans hy.1,hy.2.trans hRI.2⟩
    have hSelf : H y ∈ twoFootActionsIn H h a b y := by
      exact ⟨y,y,0,hyI.1,le_rfl,le_rfl,hyI.2,le_rfl,zero_le_one,by ring,by simp [twoFootAction]⟩
    have hLow : ∀ z ∈ twoFootActionsIn H h a b y, C y ≤ z := by
      rintro z ⟨l',r',w',hal',hl',hr',hbr',hw₀',hw₁',hy',rfl⟩
      have eL := hEq l' ⟨hal',hl'.trans hyI.2⟩
      have eR := hEq r' ⟨hyI.1.trans hr',hbr'⟩
      simpa only [twoFootAction,eL,eR] using
        twoFootEnvelope_le_action hh hG hl' hr' hw₀' hw₁' hy'
    refine le_antisymm ?_ (le_csInf ⟨H y,hSelf⟩ hLow)
    let v := (y-l)/(r-l)
    have hv₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr hy.1) hrl.le
    have hv₁ : v ≤ 1 := (div_le_one hrl).2 (by linarith only [hy.2])
    have hbay : y = (1-v)*l+v*r := by dsimp [v]; field_simp [hrl.ne']; ring
    refine csInf_le ⟨C y,hLow⟩ ⟨l,r,v,hLI.1,hy.1,hy.2,hRI.2,hv₀,hv₁,hbay,?_⟩
    have H := (hForm y hy).trans (twoFoot_canonical_action_eq hh (hl.trans hr)).symm
    simpa only [twoFootAction,hEq l hLI,hEq r hRI] using H
  refine ⟨l,r,hLI,hRI,hl,hr,?_,?_,?_,?_⟩
  · rw [hWhole l ⟨le_rfl,(hl.trans hr).le⟩]
    exact hcl.trans (hEq l hLI)
  · rw [hWhole r ⟨(hl.trans hr).le,le_rfl⟩]
    exact hcr.trans (hEq r hRI)
  · intro y hy
    rw [hWhole y ⟨hy.1.le,hy.2.le⟩,←hEq y ⟨hLI.1.trans hy.1.le,hy.2.le.trans hRI.2⟩]
    exact hall y hy
  · have hb (y : ℝ) (hy : C y = G y) : X ≤ 2*L*|x-y| := by
      have H₁ := (le_abs_self (G x-G y)).trans (hG x y)
      have H₂ := (neg_le_abs (C x-C y)).trans (twoFootEnvelope_space_lipschitz hh hG x y)
      linarith only [hΔ,H₁,H₂,hy]
    have hl' : X/(2*L) ≤ x-l := by
      apply (div_le_iff₀ (by positivity)).2
      have hw := hb l hcl
      rw [abs_of_nonneg (sub_nonneg.mpr hl.le)] at hw
      linarith only [hw]
    have hr' : X/(2*L) ≤ r-x := by
      apply (div_le_iff₀ (by positivity)).2
      have hw := hb r hcr
      rw [abs_sub_comm x r,abs_of_nonneg (sub_nonneg.mpr hr.le)] at hw
      linarith only [hw]
    have hm := mul_le_mul hl' hr' (div_nonneg hX.le (by positivity)) (sub_nonneg.mpr hl.le)
    calc
      X^2/(8*h^2*L^2) = (X/(2*L)*(X/(2*L)))/(2*h^2) := by field_simp [hh.ne',hL.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right hm (by positivity)


end KS.Stability
