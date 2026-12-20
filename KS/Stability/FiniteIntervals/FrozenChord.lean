import KS.Stability.FiniteIntervals.LocalDeepGeometry

open Set

namespace KS.Stability

/-- A receiving deep point for the finite-domain action gives a lower
gap bound throughout the protected past. Only the true heights at
three fixed spatial coordinates enter the temporal comparison. -/
theorem finiteTwoFoot_deep_gap_of_frozen_chord {H : ℝ → ℝ → ℝ}
    {a t₀ u v h x₀ L K X : ℝ} (huv : u ≤ v) (hat : a ≤ t₀)
    (hh : 0 < h) (hL : 0 < L) (hX : 0 < X)
    (hSpace : ∀ t ∈ Icc a t₀, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      |H t x-H t y| ≤ L*|x-y|)
    (hTime : ∀ t ∈ Icc a t₀, ∀ x ∈ Icc u v,
      |H t x-H t₀ x| ≤ K*(t₀-t))
    (h₀ : x₀ ∈ Icc (u+4*h*L) (v-4*h*L))
    (hGap : X ≤ H t₀ x₀-twoFootEnvelopeIn (H t₀) h u v x₀) :
    ∀ t ∈ Icc a t₀, ∀ x ∈ Icc (u+4*h*L) (v-4*h*L),
      X-2*K*(t₀-t)-2*L*|x-x₀| ≤ H t x-twoFootEnvelopeIn (H t) h u v x := by
  let G := fun t y => H t (projIcc u v huv y)
  let C := fun t => twoFootEnvelope (G t) h
  have hI0 : t₀ ∈ Icc a t₀ := ⟨hat,le_rfl⟩
  have hLip (t : ℝ) (ht : t ∈ Icc a t₀) (x y : ℝ) : |G t x-G t y| ≤ L*|x-y| :=
    clipped_height_lipschitz huv hL.le (hSpace t ht) x y
  have hT (t : ℝ) (ht : t ∈ Icc a t₀) (x : ℝ) : |G t x-G t₀ x| ≤ K*(t₀-t) :=
    hTime t ht _ (projIcc u v huv x).property
  have hE (t : ℝ) (ht : t ∈ Icc a t₀) (x : ℝ) (hx : x ∈ Icc (u+4*h*L) (v-4*h*L)) :
      twoFootEnvelopeIn (H t) h u v x = C t x :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hh huv hL.le (hSpace t ht) hx
  have hG (t : ℝ) (x : ℝ) (hx : x ∈ Icc (u+4*h*L) (v-4*h*L)) : G t x = H t x := by
    have hB : 0 ≤ 4*h*L := by positivity
    have hxI : x ∈ Icc u v := ⟨by linarith only [hx.1,hB],by linarith only [hx.2,hB]⟩
    unfold G
    rw [projIcc_of_mem huv hxI]
  rw [hE t₀ hI0 x₀ h₀,←hG t₀ x₀ h₀] at hGap
  obtain ⟨l,r,hl,hr,hatt⟩ := twoFootEnvelope_interior_feet hh (hLip t₀ hI0)
    (sub_pos.mp (hX.trans_le hGap))
  let w := (x₀-l)/(r-l)
  have hrl : 0 < r-l := sub_pos.mpr (hl.trans hr)
  have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) hrl.le
  have hw₁ : w ≤ 1 := (div_le_one hrl).2 (by linarith only [hr])
  have hx₀ : x₀ = (1-w)*l+w*r := by dsimp [w]; field_simp [hrl.ne']; ring
  intro t ht x hx
  have hLt := (le_abs_self (G t l-G t₀ l)).trans (hT t ht l)
  have hRt := (le_abs_self (G t r-G t₀ r)).trans (hT t ht r)
  have hXt := (neg_le_abs (G t x₀-G t₀ x₀)).trans (hT t ht x₀)
  have hCt : C t x₀ ≤ twoFootAction (G t) h x₀ l r w :=
    twoFootEnvelope_le_action hh (hLip t ht) hl.le hr.le hw₀ hw₁ hx₀
  change C t₀ x₀ = twoFootAction (G t₀) h x₀ l r w at hatt
  have htC : C t x₀-C t₀ x₀ ≤ K*(t₀-t) := by
    unfold twoFootAction at hCt hatt
    nlinarith only [hCt,hatt,mul_le_mul_of_nonneg_left hLt (sub_nonneg.mpr hw₁),
      mul_le_mul_of_nonneg_left hRt hw₀]
  have h₁ := (neg_le_abs (G t x-G t x₀)).trans (hLip t ht x x₀)
  have h₂ := (le_abs_self (C t x-C t x₀)).trans (twoFootEnvelope_space_lipschitz hh (hLip t ht) x x₀)
  rw [hE t ht x hx,←hG t x hx]
  linarith only [hGap,hXt,htC,h₁,h₂]


end KS.Stability
