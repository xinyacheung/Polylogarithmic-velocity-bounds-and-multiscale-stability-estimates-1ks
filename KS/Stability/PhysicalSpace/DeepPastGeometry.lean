import KS.Stability.Estimates.GapRectangleFields

open Set

namespace KS.Stability

/-- A positive gap directly forces separation from both true nearest
contacts. The coefficient below is the same measurable geometric term
used in the weak integrated material equation. -/
theorem physicalKS_deep_gap_foot_geometry (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {h a b t x L X : ℝ} (hh : 0 < h)
    (hab : a ≤ b) (ht : t ∈ Icc a b) (ht₀ : 0 < t)
    (hL : 0 < L) (hX : 0 < X)
    (hLip : ∀ y z, |physicalKSHeight φ hφ t y - physicalKSHeight φ hφ t z| ≤ L*|y-z|)
    (hGap : X ≤ physicalKSHeightGap φ hφ h t x) :
    X^2/(8*h^2*L^2) ≤ physicalKSFootGeometry φ hφ h hab (t,x) := by
  let H := physicalKSHeight φ hφ t
  let C := twoFootEnvelope H h
  have hx : C x < H x := sub_pos.mp (hX.trans_le hGap)
  have hU (y : ℝ) := (physicalKSHeight_derivative_laws φ hφ ht₀ y).1
  obtain ⟨l,r,hl,hr,hcl,hcr,hall,_⟩ := twoFootEnvelope_gap_component_feet hh hLip hU hx
  obtain ⟨hleft,hright⟩ := physicalKSFeet_eq_component φ hφ hab ht hl.le hr.le
    (sub_eq_zero.mpr hcl.symm) (sub_eq_zero.mpr hcr.symm)
    (fun y hy => sub_pos.mpr (hall y hy)) (Or.inl ⟨hl,hr⟩)
  have hb (y : ℝ) (hy : C y = H y) : X ≤ 2*L*|x-y| := by
    have H₁ := (le_abs_self (H x-H y)).trans (hLip x y)
    have H₂ := (neg_le_abs (C x-C y)).trans (twoFootEnvelope_space_lipschitz hh hLip x y)
    change X ≤ H x-C x at hGap
    linarith only [hGap,H₁,H₂,hy]
  have hl' : X/(2*L) ≤ x-l := by
    apply (div_le_iff₀ (by positivity)).2
    simpa only [abs_of_nonneg (sub_nonneg.mpr hl.le),mul_comm (x-l)] using hb l hcl
  have hr' : X/(2*L) ≤ r-x := by
    apply (div_le_iff₀ (by positivity)).2
    have hw := hb r hcr
    rw [abs_sub_comm x r,abs_of_nonneg (sub_nonneg.mpr hr.le)] at hw
    linarith only [hw]
  have hp := mul_le_mul hl' hr' (div_nonneg hX.le (by positivity)) (sub_nonneg.mpr hl.le)
  unfold physicalKSFootGeometry
  dsimp only
  rw [hleft,hright]
  calc
    X^2/(8*h^2*L^2) = (X/(2*L)*(X/(2*L)))/(2*h^2) := by field_simp [hh.ne',hL.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_right hp (by positivity)

/-- Freeze the true receiving chord at time t₀. Over the actual past,
control the two fixed endpoints and the center by their true height
increments. The spatial range then uses the true envelope Lipschitz
bound. No assumption about persistence of either foot is needed. -/
theorem physicalKS_deep_gap_from_frozen_chord (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {h a t₀ x₀ L K X : ℝ} (hh : 0 < h) (ha : 0 < a) (hat : a ≤ t₀)
    (hL : 0 < L) (_hK : 0 ≤ K) (hX : 0 < X)
    (hLip : ∀ t ∈ Icc a t₀, ∀ y z,
      |physicalKSHeight φ hφ t y - physicalKSHeight φ hφ t z| ≤ L*|y-z|)
    (hTime : ∀ t ∈ Icc a t₀, ∀ y ∈ Icc (x₀-4*h*L) (x₀+4*h*L),
      |physicalKSHeight φ hφ t y-physicalKSHeight φ hφ t₀ y| ≤ K*(t₀-t))
    (hGap : X ≤ physicalKSHeightGap φ hφ h t₀ x₀) :
    ∀ t ∈ Icc a t₀, ∀ x,
      X - 2*K*(t₀-t) - 2*L*|x-x₀| ≤ physicalKSHeightGap φ hφ h t x := by
  let H := physicalKSHeight φ hφ
  let C := fun t => twoFootEnvelope (H t) h
  have ht₀ : t₀ ∈ Icc a t₀ := ⟨hat,le_rfl⟩
  have hc : C t₀ x₀ < H t₀ x₀ := sub_pos.mp (hX.trans_le hGap)
  have hU (y : ℝ) := (physicalKSHeight_derivative_laws φ hφ (ha.trans_le hat) y).1
  obtain ⟨l,r,hl,hr,hcl,hcr,hall,hatt⟩ :=
    twoFootEnvelope_gap_component_feet hh (hLip t₀ ht₀) hU hc
  let w := (x₀-l)/(r-l)
  have hrl : 0 < r-l := sub_pos.mpr (hl.trans hr)
  have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) hrl.le
  have hw₁ : w ≤ 1 := (div_le_one hrl).2 (by linarith only [hr])
  have hx₀ : x₀ = (1-w)*l+w*r := by
    dsimp [w]; field_simp [hrl.ne']; ring
  obtain ⟨hle,hre⟩ := physicalKSFeet_eq_component φ hφ hat ht₀ hl.le hr.le
    (sub_eq_zero.mpr hcl.symm) (sub_eq_zero.mpr hcr.symm)
    (fun y hy => sub_pos.mpr (hall y hy)) (Or.inl ⟨hl,hr⟩)
  obtain ⟨hbL,hbR⟩ := physicalKSFeet_in_common_box φ hφ hh hat ht₀
    (ha.trans_le hat) hL.le (hLip t₀ ht₀) (x := x₀)
  rw [hle] at hbL
  rw [hre] at hbR
  have hspan : 0 ≤ 4*h*L := by positivity
  intro t ht x
  have hLt := (le_abs_self (H t l-H t₀ l)).trans
    (hTime t ht l ⟨hbL.1,by linarith only [hl,hspan]⟩)
  have hRt := (le_abs_self (H t r-H t₀ r)).trans
    (hTime t ht r ⟨by linarith only [hr,hspan],hbR.2⟩)
  have hXtime := (neg_le_abs (H t x₀-H t₀ x₀)).trans
    (hTime t ht x₀ ⟨by linarith only [hspan],by linarith only [hspan]⟩)
  have hCt : C t x₀ ≤ twoFootAction (H t) h x₀ l r w :=
    twoFootEnvelope_le_action hh (hLip t ht) hl.le hr.le hw₀ hw₁ hx₀
  change C t₀ x₀ = twoFootAction (H t₀) h x₀ l r w at hatt
  have htC : C t x₀-C t₀ x₀ ≤ K*(t₀-t) := by
    unfold twoFootAction at hCt hatt
    nlinarith only [hCt,hatt,mul_le_mul_of_nonneg_left hLt (sub_nonneg.mpr hw₁),
      mul_le_mul_of_nonneg_left hRt hw₀]
  have h₁ := (neg_le_abs (H t x-H t x₀)).trans (hLip t ht x x₀)
  have h₂ := (le_abs_self (C t x-C t x₀)).trans
    (twoFootEnvelope_space_lipschitz hh (hLip t ht) x x₀)
  change X ≤ H t₀ x₀-C t₀ x₀ at hGap
  change _ ≤ H t x-C t x
  linarith only [hGap,hXtime,htC,h₁,h₂]

/-- The receiving deep point gives an actual past region of strictly
positive geometric damping, on the same height weight. -/
theorem physicalKS_deep_past_geometry (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {h a t₀ x₀ L K X R : ℝ} (hh : 0 < h) (ha : 0 < a) (hat : a ≤ t₀)
    (hL : 0 < L) (hK : 0 ≤ K) (hX : 0 < X)
    (hLip : ∀ t ∈ Icc a t₀, ∀ y z,
      |physicalKSHeight φ hφ t y-physicalKSHeight φ hφ t z| ≤ L*|y-z|)
    (hTime : ∀ t ∈ Icc a t₀, ∀ y ∈ Icc (x₀-4*h*L) (x₀+4*h*L),
      |physicalKSHeight φ hφ t y-physicalKSHeight φ hφ t₀ y| ≤ K*(t₀-t))
    (hGap : X ≤ physicalKSHeightGap φ hφ h t₀ x₀)
    (hBudget : 2*K*(t₀-a)+2*L*R ≤ X/2) :
    ∀ t ∈ Icc a t₀, ∀ x, |x-x₀| ≤ R →
      (X/2)^2/(8*h^2*L^2) ≤ physicalKSFootGeometry φ hφ h hat (t,x) := by
  intro t ht x hx
  apply physicalKS_deep_gap_foot_geometry φ hφ hh hat ht (ha.trans_le ht.1) hL (half_pos hX) (hLip t ht)
  have hm := physicalKS_deep_gap_from_frozen_chord φ hφ hh ha hat hL hK hX hLip hTime hGap t ht x
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 t₀) (by positivity : 0 ≤ 2*K)
  have h₂ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*L)
  linarith only [hm,h₁,h₂,hBudget]


end KS.Stability
