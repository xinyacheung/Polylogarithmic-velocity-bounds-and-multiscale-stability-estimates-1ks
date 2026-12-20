import KS.Stability.FiniteIntervals.HLActualCapMass
open Set
namespace KS.Stability
/-- The nonzero derivatives of the actual cutoff see the same quadratic
drop, in the coordinates and at the radius of the actual supporting cap. -/
theorem finite_HL_cap_ring_drop {F : ℝ → ℝ → ℝ} {t y s z q m ρ w : ℝ}
    (hρ : 0<ρ) (hw : 0<w)
    (support : F t y+q*(s-t)+m*(z-y)-((s-t)^2+(z-y)^2)/(2*ρ)≤F s z)
    (active : deriv (fun v => hLCut t y w v z) s≠0 ∨ deriv (hLCut t y w s) z≠0) :
    hLCapTest (F t y) t y q m ρ s z-F s z ≤ -(w^2/(2*ρ)) := by
  obtain ⟨K,hK,cut⟩ := HL_cut_derivatives
  obtain ⟨_,_,T,X,_,_,loc⟩ := cut hw t y s z
  rw [T.deriv,X.deriv] at active
  have B : w^2≤(s-t)^2+(z-y)^2 := by
    rcases loc active with A|A
    · nlinarith only [mul_self_le_mul_self hw.le A,sq_abs (s-t),sq_nonneg (z-y)]
    · nlinarith only [mul_self_le_mul_self hw.le A,sq_abs (z-y),sq_nonneg (s-t)]
  have split : ((s-t)^2+(z-y)^2)/ρ=2*(((s-t)^2+(z-y)^2)/(2*ρ)) := by field_simp [hρ.ne']
  dsimp only [hLCapTest]
  rw [split]
  linarith only [support,div_le_div_of_nonneg_right B (show 0≤2*ρ by positivity)]
end KS.Stability

