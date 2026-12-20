import KS.Stability.FiniteIntervals.EnvelopeSupportingSlope
import KS.Stability.FiniteIntervals.LocalDeepGeometry

open Set

namespace KS.Stability

/-- A lower supporting parabola at an interior buffered point has
speed bounded by the current local height Lipschitz constant. -/
theorem finiteTwoFoot_supporting_slope_abs_le {H : ℝ → ℝ} {a b h L x p : ℝ}
    (hab : a ≤ b) (hh : 0 < h) (hL : 0 < L)
    (hH : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |H y-H z| ≤ L*|y-z|)
    (hx : x ∈ Ioo (a+4*h*L) (b-4*h*L))
    (hP : ∀ z ∈ Icc a b,
      twoFootEnvelopeIn H h a b x + p*(z-x)-(z-x)^2/(2*h) ≤ H z) :
    |p| ≤ L := by
  let G := fun z => H (projIcc a b hab z)
  let C := twoFootEnvelopeIn H h a b
  let lo := a+4*h*L
  let hi := b-4*h*L
  have hB : 0 ≤ 4*h*L := by positivity
  have hLip := clipped_height_lipschitz hab hL.le hH
  have hE (z : ℝ) (hz : z ∈ Icc lo hi) : C z = twoFootEnvelope G h z :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hh hab hL.le hH hz
  have hxI : x ∈ Icc lo hi := ⟨hx.1.le,hx.2.le⟩
  have hCe (z : ℝ) (hz : z ∈ Icc lo hi) :
      C x + p*(z-x)-(z-x)^2/(2*h) ≤ C z := by
    have hz' : z ∈ Icc a b := ⟨by linarith only [hz.1,hB],by linarith only [hz.2,hB]⟩
    refine finiteTwoFoot_ge_lower_parabola (p := p-(z-x)/h) hz' ?_
    intro y hy
    have E : (C x + p*(z-x)-(z-x)^2/(2*h))+(p-(z-x)/h)*(y-z)-(y-z)^2/(2*h) =
        C x+p*(y-x)-(y-x)^2/(2*h) := by field_simp [hh.ne']; ring
    rw [E]
    exact hP y hy
  have hUpper (z : ℝ) (hz : z ∈ Icc lo hi) : C z-C x ≤ L*|z-x| :=
    (le_abs_self _).trans (by
      rw [hE z hz,hE x hxI]
      exact twoFootEnvelope_space_lipschitz hh hLip z x)
  apply abs_le.mpr
  constructor
  · by_contra! hbad
    let d := min (x-lo) (h*(-p-L))
    have hd : 0 < d := lt_min (sub_pos.mpr hx.1) (mul_pos hh (by linarith))
    have hd₁ : d ≤ x-lo := min_le_left _ _
    have hd₂ : d ≤ h*(-p-L) := min_le_right _ _
    have hz : x-d ∈ Icc lo hi := ⟨by linarith only [hd₁],by linarith only [hx.2,hd]⟩
    have E := hCe (x-d) hz
    have H := hUpper (x-d) hz
    rw [show x-d-x = -d by ring] at E H
    rw [abs_neg,abs_of_pos hd] at H
    have D : -p-L ≤ d/(2*h) := by
      apply (mul_le_mul_iff_right₀ hd).1
      have hb : (d^2)/(2*h) = d*(d/(2*h)) := by ring
      rw [neg_sq,hb] at E
      nlinarith only [E,H]
    have D' := (le_div_iff₀ (by positivity : 0 < 2*h)).1 D
    nlinarith only [D',hd₂,mul_pos hh (show 0 < -p-L by linarith)]
  · by_contra! hbad
    let d := min (hi-x) (h*(p-L))
    have hd : 0 < d := lt_min (sub_pos.mpr hx.2) (mul_pos hh (sub_pos.mpr hbad))
    have hd₁ : d ≤ hi-x := min_le_left _ _
    have hd₂ : d ≤ h*(p-L) := min_le_right _ _
    have hz : x+d ∈ Icc lo hi := ⟨by linarith only [hx.1,hd],by linarith only [hd₁]⟩
    have E := hCe (x+d) hz
    have H := hUpper (x+d) hz
    rw [show x+d-x = d by ring] at E H
    rw [abs_of_pos hd] at H
    have D : p-L ≤ d/(2*h) := by
      apply (mul_le_mul_iff_right₀ hd).1
      have hb : (d^2)/(2*h) = d*(d/(2*h)) := by ring
      rw [hb] at E
      nlinarith only [E,H]
    have D' := (le_div_iff₀ (by positivity : 0 < 2*h)).1 D
    nlinarith only [D',hd₂,mul_pos hh (sub_pos.mpr hbad)]


end KS.Stability
