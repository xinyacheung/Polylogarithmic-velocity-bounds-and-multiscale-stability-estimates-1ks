import KS.Stability.Clamped.ReverseMotherShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The factor 13 controls the three actual derivatives together at a
slice; the scalar center of a moving observation is common to all slots. -/
theorem physical_tilt_return_slice {p dp z : CellL2} (hj : CellZeroTraceJet p dp z)
    (d β a k : ℝ) (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k) :
    let X := cellExp β p
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    d⁻¹^4*‖a • cellExp β z‖^2+d⁻¹^2*‖a • cellExp β dp‖^2+k^4*‖a • X‖^2≤
      13*(d⁻¹^4*‖a • Z‖^2+k^4*‖a • X‖^2) := by
  intro X Z
  have H := exp_return_derivatives_bound hj d β k hd hk hβ
  have h₁ : d⁻¹^2*‖cellExp β dp‖^2≤d⁻¹^4*‖Z‖^2+3*k^2*‖X‖^2 := by
    simpa only [mul_pow,X,Z] using H.1
  have h₂ : d⁻¹^4*‖cellExp β z‖^2≤9*(d⁻¹^4*‖Z‖^2)+9*k^4*‖X‖^2 := by
    simpa only [mul_pow,← pow_mul,mul_assoc,X,Z] using H.2
  have hkk : k^2≤k^4 := by nlinarith [sq_nonneg (k^2-1)]
  have hraw : d⁻¹^4*‖cellExp β z‖^2+d⁻¹^2*‖cellExp β dp‖^2+k^4*‖X‖^2≤
      13*(d⁻¹^4*‖Z‖^2+k^4*‖X‖^2) := by
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hkk (sq_nonneg ‖X‖),
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hd.le) 4) (sq_nonneg ‖Z‖)]
  have hscaled := mul_le_mul_of_nonneg_left hraw (sq_nonneg ‖a‖)
  simp only [norm_smul,mul_pow]
  convert hscaled using 1 <;> ring
/-- Both receiver tilts measured on the very same jet. -/
theorem moving_mother_two_tilt_slice {p dp z : CellL2} (hj : CellZeroTraceJet p dp z)
    (d β o₁ o₂ k : ℝ) (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k) :
    let G := fun b o => d⁻¹^4*‖Real.exp (-o) • (cellExp b z+(2*b) • cellExp b dp+b^2 • cellExp b p)‖^2+
      k^4*‖Real.exp (-o) • cellExp b p‖^2
    (motherJetNorm (normalizedAffineTilt β o₁) (normalizedAffineTilt (-β) o₂) d k p dp z)^2≤
      78*(G β o₁+G (-β) o₂) := by
  intro G
  have S := normalized_mother_square β o₁ o₂ d k p dp z
  have L := physical_tilt_return_slice hj d β (Real.exp (-o₁)) k hd hk hβ
  have R := physical_tilt_return_slice hj d (-β) (Real.exp (-o₂)) k hd hk (by simpa only [abs_neg] using hβ)
  dsimp only [G] at *
  linarith only [S,L,R]
end KS.Stability