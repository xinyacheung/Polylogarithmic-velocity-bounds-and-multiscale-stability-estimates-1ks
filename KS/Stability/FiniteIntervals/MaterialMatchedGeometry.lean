import KS.Stability.FiniteIntervals.GeometrySameFeet
import KS.Stability.FiniteIntervals.EnvelopeMaterial

open Set Filter MeasureTheory
open scoped NNReal

namespace KS.Stability

/-- On the common true shell, the measured field used in the time-space
integral is exactly the geometric term of the finite material law. -/
theorem finiteTwoFoot_ae_material_with_measurable_geometry {H U e : ℝ → ℝ → ℝ}
    {a b h L x t₀ t₁ : ℝ} {K : NNReal} (hab : a ≤ b) (hTimes : t₀ ≤ t₁)
    (hh : 0 < h) (hL : 0 < L)
    (hx : x ∈ Ioo (a+4*h*L) (b-4*h*L))
    (hBuf : ∀ y, |y-x| ≤ 4*h*L → y ∈ Icc (a+4*h*L) (b-4*h*L))
    (hLip : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |H t y-H t z| ≤ L*|y-z|)
    (hTime : ∀ y ∈ Icc a b, LipschitzOnWith K (fun t => H t y) (Ioo t₀ t₁))
    (hH : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo a b, HasDerivAt (fun s => H s y) (e t y-(U t y)^2/2) t)
    (hX : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ Ioo a b, HasDerivAt (H t) (U t y) y) :
    let Δ := fun t y => H t y-twoFootEnvelopeIn (H t) h a b y
    ∀ᵐ t : ℝ, t ∈ Ioo t₀ t₁ → 0 < Δ t x →
      ∃ l r dt dx, l ∈ Ioo a b ∧ r ∈ Ioo a b ∧ l < x ∧ x < r ∧
        HasDerivAt (fun s => Δ s x) dt t ∧ HasDerivAt (Δ t) dx x ∧
        let w := (x-l)/(r-l)
        dt+U t x*dx = e t x-((1-w)*e t l+w*e t r)+
          finiteClippedEnvelopeGeometry H hTimes hab h (t,x)+dx^2/2 := by
  dsimp only
  filter_upwards [finiteTwoFoot_ae_material_at_fixed_point hab hh hL hx hLip hTime hH hX] with t ht
  intro hi hGap
  obtain ⟨l,r,c,p,hLi,hRi,hl,hr,hcl,hcr,hall,ht',hx',hm⟩ := ht hi hGap
  have E := finiteClippedEnvelopeGeometry_eq_actual_feet hTimes hab hh hL
    (show t ∈ Icc t₀ t₁ from ⟨hi.1.le,hi.2.le⟩) hBuf (hLip t hi) hl hr hcl hcr hall
  exact ⟨l,r,e t x-(U t x)^2/2-c,U t x-p,hLi,hRi,hl,hr,ht',hx',by rw [E]; exact hm⟩


end KS.Stability
