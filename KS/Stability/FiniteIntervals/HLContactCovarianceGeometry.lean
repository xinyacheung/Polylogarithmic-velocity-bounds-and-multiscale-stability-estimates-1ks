import KS.Stability.FiniteIntervals.HLCovariancePrice
import KS.Stability.FiniteIntervals.HLActualAveragedContact
open Set MeasureTheory
namespace KS.Stability
/-- Oscillation of both covariance coefficients on the same true square.
The affine part of the time coefficient disappears on centering. -/
theorem finite_HL_contact_covariance_geometry {t y w ρ m m₀ D q err : ℝ}
    (_hw : 0<w) (hρ : 0<ρ) (mb : |m|≤1) (mean : |m-m₀|≤6*w/ρ+err)
    (narrow : 6*w/ρ≤D/512) (ringBound : err≤D/512) (_pos : 0≤D) :
    let k₀ := q+m*m₀-m^2/2
    let psix := fun z : ℝ => m₀-2*(z-y)/ρ
    ∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w),
      |q-2*(s-t)/ρ+m*psix z-m^2/2-k₀|≤D/256 ∧ |psix z-m|≤3*D/512 := by
  intro k₀ psix s hs z hz
  have B (u a : ℝ) (h : u∈Icc (a-3*w) (a+3*w)) : |2*(u-a)/ρ|≤6*w/ρ := by
    rw [abs_div,abs_of_pos hρ,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ hρ.le
    have H : |u-a|≤3*w := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    linarith
  have X := (B z y hz).trans narrow
  have T := (B s t hs).trans narrow
  have MX := mul_le_mul mb X (abs_nonneg _) zero_le_one
  rw [←abs_mul,one_mul] at MX
  constructor
  · have eq : q-2*(s-t)/ρ+m*psix z-m^2/2-k₀= -(2*(s-t)/ρ)-m*(2*(z-y)/ρ) := by dsimp [k₀,psix]; ring
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_neg]
    linarith
  · have eq : psix z-m=(m₀-m)-2*(z-y)/ρ := by dsimp [psix]; ring
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_sub_comm m₀ m]
    linarith
end KS.Stability
