import KS.Stability.FiniteIntervals.MaterialAtThreePoints
import KS.Stability.FiniteIntervals.LocalDeepGeometry
import KS.Stability.Estimates.TwoFootTimeRegularity

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- At each fixed point in the protected buffer the true restricted
envelope has the material law almost everywhere in time. The two
feet are the actual endpoints of the strict gap, inside the domain. -/
theorem finiteTwoFoot_ae_material_at_fixed_point {H U e : ℝ → ℝ → ℝ}
    {a b h L x t₀ t₁ : ℝ} {K : NNReal} (hab : a ≤ b) (hh : 0 < h) (hL : 0 < L)
    (hx : x ∈ Ioo (a+4*h*L) (b-4*h*L))
    (hLip : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |H t y-H t z| ≤ L*|y-z|)
    (hTime : ∀ y ∈ Icc a b, LipschitzOnWith K (fun t => H t y) (Ioo t₀ t₁))
    (hH : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo a b, HasDerivAt (fun s => H s y) (e t y-(U t y)^2/2) t)
    (hX : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo a b, HasDerivAt (H t) (U t y) y) :
    let Δ := fun t y => H t y-twoFootEnvelopeIn (H t) h a b y
    ∀ᵐ t : ℝ, t ∈ Ioo t₀ t₁ → 0 < Δ t x →
      ∃ l r c p, l ∈ Ioo a b ∧ r ∈ Ioo a b ∧ l < x ∧ x < r ∧
        twoFootEnvelopeIn (H t) h a b l = H t l ∧
        twoFootEnvelopeIn (H t) h a b r = H t r ∧
        (∀ y ∈ Ioo l r, twoFootEnvelopeIn (H t) h a b y < H t y) ∧
        let w := (x-l)/(r-l)
        let dt := e t x-(U t x)^2/2-c
        let dx := U t x-p
        HasDerivAt (fun s => Δ s x) dt t ∧ HasDerivAt (Δ t) dx x ∧
          dt+U t x*dx = e t x-((1-w)*e t l+w*e t r)+
            (x-l)*(r-x)/(2*h^2)+(U t x-p)^2/2 := by
  dsimp only
  let G := fun t y => H t (projIcc a b hab y)
  let C := fun t => twoFootEnvelope (G t) h
  have hB : 0 < 4*h*L := by positivity
  have hxi : x ∈ Ioo a b := ⟨by linarith only [hx.1,hB],by linarith only [hx.2,hB]⟩
  have hGL (t : ℝ) (ht : t ∈ Ioo t₀ t₁) (y z : ℝ) : |G t y-G t z| ≤ L*|y-z| :=
    clipped_height_lipschitz hab hL.le (hLip t ht) y z
  have hG (t y : ℝ) (hy : y ∈ Icc a b) : G t y = H t y := by unfold G; rw [projIcc_of_mem hab hy]
  have hE (t : ℝ) (ht : t ∈ Ioo t₀ t₁) (y : ℝ) (hy : y ∈ Icc (a+4*h*L) (b-4*h*L)) :
      twoFootEnvelopeIn (H t) h a b y = C t y :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hh hab hL.le (hLip t ht) hy
  have hGT (y : ℝ) (_ : y ∈ Icc (x-4*h*L) (x+4*h*L)) :
      LipschitzOnWith K (fun t => G t y) (Ioo t₀ t₁) :=
    hTime _ (projIcc a b hab y).property
  filter_upwards [twoFootEnvelope_ae_differentiableAt_time (x := x) hh hGL hGT] with t ht
  intro hti hgap
  have hp : C t x < G t x := by
    rw [hG t x ⟨hxi.1.le,hxi.2.le⟩,← hE t hti x ⟨hx.1.le,hx.2.le⟩]
    exact sub_pos.mp hgap
  obtain ⟨l,r,hl,hr,hcl,hcr,hall,hatt⟩ :=
    twoFootEnvelope_gap_component_feet_of_lipschitz hh (hGL t hti) hp
  let w := (x-l)/(r-l)
  have hlr : 0 < r-l := sub_pos.mpr (hl.trans hr)
  have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) hlr.le
  have hw₁ : w ≤ 1 := (div_le_one hlr).2 (by linarith only [hr])
  have hbar : x = (1-w)*l+w*r := by dsimp [w]; field_simp [hlr.ne']; ring
  have hSpan : r-l < 4*h*L := by
    by_contra! hWide
    have H := twoFootAction_span_bound hh (hGL t hti) hl.le hr.le (hl.trans hr) hw₀ hw₁ hbar
    have hCoef : 0 ≤ 1/(2*h)-2*L/(r-l) := by
      apply sub_nonneg.mpr
      exact (div_le_div_iff₀ hlr (by positivity)).2 (by nlinarith only [hWide])
    have hPr := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)) hCoef
    rw [←hatt] at H
    exact False.elim (not_le_of_gt hp (by linarith only [hPr,H]))
  have hLi : l ∈ Ioo a b := ⟨by linarith only [hx.1,hSpan,hr],hl.trans hxi.2⟩
  have hRi : r ∈ Ioo a b := ⟨hxi.1.trans hr,by linarith only [hx.2,hSpan,hl]⟩
  have hI (y : ℝ) (hy : y ∈ Icc l r) : y ∈ Icc a b :=
    ⟨hLi.1.le.trans hy.1,hy.2.trans hRi.2.le⟩
  have hWhole (y : ℝ) (hy : y ∈ Icc l r) : twoFootEnvelopeIn (H t) h a b y = C t y := by
    have hs : H t y ∈ twoFootActionsIn (H t) h a b y := by
      exact ⟨y,y,0,(hI y hy).1,le_rfl,le_rfl,(hI y hy).2,le_rfl,zero_le_one,by ring,by simp [twoFootAction]⟩
    have hLo : ∀ z ∈ twoFootActionsIn (H t) h a b y, C t y ≤ z := by
      rintro z ⟨u,v,k,hu,hu',hv',hv,hk₀,hk₁,Hk,rfl⟩
      have eL := hG t u ⟨hu,hu'.trans (hI y hy).2⟩
      have eR := hG t v ⟨(hI y hy).1.trans hv',hv⟩
      simpa only [twoFootAction,eL,eR] using
        twoFootEnvelope_le_action hh (hGL t hti) hu' hv' hk₀ hk₁ Hk
    refine le_antisymm ?_ (le_csInf ⟨H t y,hs⟩ hLo)
    let w' := (y-l)/(r-l)
    have hw₀' : 0 ≤ w' := div_nonneg (sub_nonneg.mpr hy.1) hlr.le
    have hw₁' : w' ≤ 1 := (div_le_one hlr).2 (by linarith only [hy.2])
    have hbar' : y = (1-w')*l+w'*r := by dsimp [w']; field_simp [hlr.ne']; ring
    refine csInf_le ⟨C t y,hLo⟩ ⟨l,r,w',hLi.1.le,hy.1,hy.2,hRi.2.le,hw₀',hw₁',hbar',?_⟩
    have H := (twoFootEnvelope_eq_on_chord hh (hGL t hti) hl hr hatt y hy).trans
      (twoFoot_canonical_action_eq hh (hl.trans hr)).symm
    simpa only [twoFootAction,hG t l ⟨hLi.1.le,hLi.2.le⟩,hG t r ⟨hRi.1.le,hRi.2.le⟩] using H
  have hD₁ (y : ℝ) (hy : y ∈ Ioo a b) :
      HasDerivAt (fun s => G s y) (e t y-(U t y)^2/2) t := by
    have eq : (fun s => G s y) = fun s => H s y :=
      funext fun s => hG s y ⟨hy.1.le,hy.2.le⟩
    rw [eq]
    exact hH t hti y hy
  have hD₂ (y : ℝ) (hy : y ∈ Ioo a b) : HasDerivAt (G t) (U t y) y := by
    have hN : ∀ᶠ z in 𝓝 y, z ∈ Ioo a b := Ioo_mem_nhds hy.1 hy.2
    exact (hX t hti y hy).congr_of_eventuallyEq (hN.mono fun z hz => hG t z ⟨hz.1.le,hz.2.le⟩)
  have hN : ∀ᶠ s in 𝓝 t, s ∈ Ioo t₀ t₁ := Ioo_mem_nhds hti.1 hti.2
  have hcx : ∀ᶠ y in 𝓝 x, y ∈ Ioo l r := Ioo_mem_nhds hl hr
  have H := twoFootEnvelope_material_at_three_points hh (hN.mono hGL) hl hr hatt (ht hti).hasDerivAt
    (twoFootEnvelope_hasDerivAt_of_interior_feet hh (hGL t hti) hl hr hatt)
    (hD₁ l hLi) (hD₁ x hxi) (hD₁ r hRi) (hD₂ l hLi) (hD₂ x hxi) (hD₂ r hRi)
  dsimp only at H
  obtain ⟨Ht,Hx,Hm⟩ := H
  refine ⟨l,r,deriv (fun s => C s x) t,liftedChordSlope (G t) h l r-x/h,hLi,hRi,hl,hr,?_,?_,?_,?_,?_,Hm⟩
  · rw [hWhole l ⟨le_rfl,(hl.trans hr).le⟩]
    exact hcl.trans (hG t l ⟨hLi.1.le,hLi.2.le⟩)
  · rw [hWhole r ⟨(hl.trans hr).le,le_rfl⟩]
    exact hcr.trans (hG t r ⟨hRi.1.le,hRi.2.le⟩)
  · intro y hy
    rw [hWhole y ⟨hy.1.le,hy.2.le⟩,← hG t y (hI y ⟨hy.1.le,hy.2.le⟩)]
    exact hall y hy
  · apply Ht.congr_of_eventuallyEq
    exact hN.mono fun s hs => by
      change H s x-twoFootEnvelopeIn (H s) h a b x = G s x-C s x
      rw [hG s x ⟨hxi.1.le,hxi.2.le⟩,hE s hs x ⟨hx.1.le,hx.2.le⟩]
  · apply Hx.congr_of_eventuallyEq
    exact hcx.mono fun y hy => by
      change H t y-twoFootEnvelopeIn (H t) h a b y = G t y-C t y
      rw [hG t y (hI y ⟨hy.1.le,hy.2.le⟩),hWhole y ⟨hy.1.le,hy.2.le⟩]


end KS.Stability
