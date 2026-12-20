import KS.Stability.FiniteIntervals.EnvelopeLocalSlope
import KS.Stability.DeepWings.ActualForesightOrder
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- An attained strict chord, with a supporting line for the same
clipped height and with both feet inside the true box, supplies two
genuine minimizers of the finite Hopf–Lax value. The observer position
is age times the lifted chord slope. -/
theorem actual_deep_wing_chord_shock {H : ℝ → ℝ} {a b h x l r L : ℝ}
    (ab : a≤b) (hp : 0<h) (Lp : 0≤L)
    (lip : ∀ x∈Icc a b,∀ y∈Icc a b,|H x-H y|≤L*|x-y|)
    (lm : l∈Icc a b) (rm : r∈Icc a b) (lx : l<x) (xr : x<r) :
    let G := fun y => H (projIcc a b ab y)
    let z := h*liftedChordSlope G h l r
    twoFootEnvelope G h x=twoFootAction G h x l r ((x-l)/(r-l)) →
    (∀ y∈Icc a b,shallowForesightAction H h z l≤shallowForesightAction H h z y) ∧
    (∀ y∈Icc a b,shallowForesightAction H h z r≤shallowForesightAction H h z y) := by
  intro G z att
  have Lip := clipped_height_lipschitz ab Lp lip
  have Hsup := twoFootEnvelope_lifted_support hp Lip lx xr att
  have Id (y : ℝ) (hy : y∈Icc a b) : G y=H y := by
    change H (projIcc a b ab y)=H y
    rw [projIcc_of_mem ab hy]
  have line (y : ℝ) (hy : y∈Icc a b) :
      H l+l^2/(2*h)+(y-l)*liftedChordSlope G h l r≤H y+y^2/(2*h) := by
    have H := Hsup y
    change G l+l^2/(2*h)+(y-l)*liftedChordSlope G h l r≤G y+y^2/(2*h) at H
    rwa [Id l lm,Id y hy] at H
  have span : 0<r-l := sub_pos.mpr (lx.trans xr)
  have contacts : H l+l^2/(2*h)+(r-l)*liftedChordSlope G h l r=H r+r^2/(2*h) := by
    unfold liftedChordSlope
    rw [Id l lm,Id r rm,mul_div_cancel₀ _ span.ne']
    ring
  have link (y : ℝ) : shallowForesightAction H h z y=
      H y+y^2/(2*h)-y*liftedChordSlope G h l r+z^2/(2*h) := by
    unfold shallowForesightAction
    dsimp only [z]
    field_simp [hp.ne']
    ring
  constructor
  · intro y hy
    rw [link l,link y]
    linarith only [line y hy]
  · intro y hy
    rw [link r,link y]
    linarith only [line y hy,contacts]

end KS.Stability
