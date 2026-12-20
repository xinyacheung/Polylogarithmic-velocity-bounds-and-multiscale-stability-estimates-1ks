import KS.Stability.FiniteIntervals.DeepColumnVolume

open Set Filter

namespace KS.Stability

/-- Two strict components containing the same point and ending at
contacts must have the same endpoints. -/
theorem finite_gap_endpoints_unique {C H : ℝ → ℝ} {x l r L R : ℝ}
    (hl : l < x) (hr : x < r) (hL : L < x) (hR : x < R)
    (hcL : C l = H l) (hcR : C r = H r) (hcL' : C L = H L) (hcR' : C R = H R)
    (hInner : ∀ y ∈ Ioo l r, C y < H y)
    (hInner' : ∀ y ∈ Ioo L R, C y < H y) : l = L ∧ r = R := by
  constructor
  · rcases lt_trichotomy l L with h|h|h
    · exact False.elim ((hInner L ⟨h,hL.trans hr⟩).ne hcL')
    · exact h
    · exact False.elim ((hInner' l ⟨h,hl.trans hR⟩).ne hcL)
  · rcases lt_trichotomy r R with h|h|h
    · exact False.elim ((hInner' r ⟨hL.trans hr,h⟩).ne hcR)
    · exact h
    · exact False.elim ((hInner R ⟨hl.trans hR,h⟩).ne hcR')

/-- With the explicit common-foot shell buffer, the measurable
time-space geometry is exactly the product appearing in the actual
finite-domain material formula. -/
theorem finiteClippedEnvelopeRays_eq_actual_feet {H : ℝ → ℝ → ℝ}
    {a b u v h L t x l r : ℝ} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h) (hL : 0 < L)
    (ht : t ∈ Icc a b)
    (hBuf : ∀ y, |y-x| ≤ 4*h*L → y ∈ Icc (u+4*h*L) (v-4*h*L))
    (hH : ∀ y ∈ Icc u v, ∀ z ∈ Icc u v, |H t y-H t z| ≤ L*|y-z|)
    (hl : l < x) (hr : x < r)
    (hcL : twoFootEnvelopeIn (H t) h u v l = H t l)
    (hcR : twoFootEnvelopeIn (H t) h u v r = H t r)
    (hInner : ∀ y ∈ Ioo l r, twoFootEnvelopeIn (H t) h u v y < H t y) :
    gapRayLength (finiteClippedEnvelopeGap H hab huv h) (-1) (t,x) = x-l ∧
      gapRayLength (finiteClippedEnvelopeGap H hab huv h) 1 (t,x) = r-x := by
  let G := fun y => H t (projIcc u v huv y)
  let C := twoFootEnvelope G h
  let f := finiteClippedEnvelopeGap H hab huv h
  have hL' := clipped_height_lipschitz huv hL.le hH
  have hB : 0 ≤ 4*h*L := by positivity
  have hEq (y : ℝ) (hy : y ∈ Icc (u+4*h*L) (v-4*h*L)) :
      twoFootEnvelopeIn (H t) h u v y = C y :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hh huv hL.le hH hy
  have hC (y : ℝ) (hy : y ∈ Icc (u+4*h*L) (v-4*h*L)) : G y = H t y := by
    have H : y ∈ Icc u v := ⟨by linarith only [hy.1,hB],by linarith only [hy.2,hB]⟩
    unfold G
    rw [projIcc_of_mem huv (show y ∈ Icc u v from H)]
  have hx : x ∈ Icc (u+4*h*L) (v-4*h*L) := hBuf x (by simpa only [sub_self,abs_zero] using hB)
  have hg : C x < G x := by rw [← hEq x hx,hC x hx]; exact hInner x ⟨hl,hr⟩
  obtain ⟨l',r',hl',hr',hcl,hcr,hall,hatt⟩ :=
    twoFootEnvelope_gap_component_feet_of_lipschitz hh hL' hg
  have hSpan : r'-l' < 4*h*L := by
    let w := (x-l')/(r'-l')
    have hlr : 0 < r'-l' := sub_pos.mpr (hl'.trans hr')
    have hw₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl'.le) hlr.le
    have hw₁ : w ≤ 1 := (div_le_one hlr).2 (by linarith only [hr'])
    have hbar : x = (1-w)*l'+w*r' := by dsimp [w]; field_simp [hlr.ne']; ring
    by_contra! hWide
    have H := twoFootAction_span_bound hh hL' hl'.le hr'.le (hl'.trans hr') hw₀ hw₁ hbar
    have hCoef : 0 ≤ 1/(2*h)-2*L/(r'-l') := by
      apply sub_nonneg.mpr
      exact (div_le_div_iff₀ hlr (by positivity)).2 (by nlinarith only [hWide])
    have hPr := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl'.le) (sub_nonneg.mpr hr'.le)) hCoef
    rw [←hatt] at H
    exact False.elim (not_le_of_gt hg (by linarith only [hPr,H]))
  have hWhole (y : ℝ) (hy : y ∈ Icc l' r') : y ∈ Icc (u+4*h*L) (v-4*h*L) :=
    hBuf y (abs_le.mpr ⟨by linarith only [hSpan,hr',hy.1],by linarith only [hSpan,hl',hy.2]⟩)
  have hL'' := hWhole l' ⟨le_rfl,(hl'.trans hr').le⟩
  have hR'' := hWhole r' ⟨(hl'.trans hr').le,le_rfl⟩
  have hInner' (y : ℝ) (hy : y ∈ Ioo l' r') :
      twoFootEnvelopeIn (H t) h u v y < H t y := by
    have B := hWhole y ⟨hy.1.le,hy.2.le⟩
    rw [hEq y B,← hC y B]
    exact hall y hy
  obtain ⟨eL,eR⟩ := finite_gap_endpoints_unique hl hr hl' hr' hcL hcR
    ((hEq l' hL'').trans (hcl.trans (hC l' hL'')))
    ((hEq r' hR'').trans (hcr.trans (hC r' hR''))) hInner hInner'
  have hf (y : ℝ) : f (t,y) = G y-C y := by
    dsimp only [f,finiteClippedEnvelopeGap,Prod.fst,Prod.snd]
    rw [projIcc_of_mem hab ht]
  have hLeft : gapRayLength f (-1) (t,x) = x-l' := by
    refine gapRayLength_eq_first_contact (sub_nonneg.mpr hl'.le) ?_ ?_
    · change f (t,x+(-1)*(x-l')) = 0
      rw [show x+(-1)*(x-l')=l' by ring,hf]
      exact sub_eq_zero.mpr hcl.symm
    · intro z hz
      change 0 < f (t,x+(-1)*z)
      rw [hf]
      exact sub_pos.mpr (hall _ ⟨by linarith only [hz.2],by linarith only [hz.1,hr']⟩)
  have hRight : gapRayLength f 1 (t,x) = r'-x := by
    refine gapRayLength_eq_first_contact (sub_nonneg.mpr hr'.le) ?_ ?_
    · change f (t,x+1*(r'-x)) = 0
      rw [show x+1*(r'-x)=r' by ring,hf]
      exact sub_eq_zero.mpr hcr.symm
    · intro z hz
      change 0 < f (t,x+1*z)
      rw [hf]
      exact sub_pos.mpr (hall _ ⟨by linarith only [hz.1,hl'],by linarith only [hz.2]⟩)
  exact ⟨hLeft.trans (by rw [eL]),hRight.trans (by rw [eR])⟩

theorem finiteClippedEnvelopeGeometry_eq_actual_feet {H : ℝ → ℝ → ℝ}
    {a b u v h L t x l r : ℝ} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h) (hL : 0 < L)
    (ht : t ∈ Icc a b)
    (hBuf : ∀ y, |y-x| ≤ 4*h*L → y ∈ Icc (u+4*h*L) (v-4*h*L))
    (hH : ∀ y ∈ Icc u v, ∀ z ∈ Icc u v, |H t y-H t z| ≤ L*|y-z|)
    (hl : l < x) (hr : x < r)
    (hcL : twoFootEnvelopeIn (H t) h u v l = H t l)
    (hcR : twoFootEnvelopeIn (H t) h u v r = H t r)
    (hInner : ∀ y ∈ Ioo l r, twoFootEnvelopeIn (H t) h u v y < H t y) :
    finiteClippedEnvelopeGeometry H hab huv h (t,x) = (x-l)*(r-x)/(2*h^2) := by
  obtain ⟨hL',hR'⟩ := finiteClippedEnvelopeRays_eq_actual_feet hab huv hh hL ht hBuf hH
    hl hr hcL hcR hInner
  unfold finiteClippedEnvelopeGeometry
  dsimp only
  rw [hL',hR']


end KS.Stability
