import KS.Stability.PhysicalSpace.FlankReferenceFields
import KS.Stability.PhysicalSpace.FlankWeakClampedForm

open Set MeasureTheory

namespace KS.Stability

/-- The signed pure side of Q4 uses the complete clamped cell.
Writing the frozen form by subtracting the exact coefficient residual
retains the same leading coefficient, test, and physical pressure. -/
theorem physicalFlank_reference_cell_exact_defect (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (l u : ℝ) (hlu : l ≤ u) (P : ℝ → ℝ)
    (hP : Differentiable ℝ P) (hPac : AbsolutelyContinuousOnInterval P l u)
    (hDac : AbsolutelyContinuousOnInterval (deriv P) l u)
    (hl : P l = 0) (hu : P u = 0) (hDl : deriv P l = 0) (hDu : deriv P u = 0) :
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let U := C.velocity
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let D := deriv P
    let Q := deriv D
    let W := fun j => iteratedDeriv j w
    let g := fun x => -Q x*(w x*Q x+2*W 1 x*D x+W 2 x*P x)+
      D x*(w x*D x+W 1 x*P x)-U x*w x*P x*D x+wt x*(P x)^2/2
    let R := fun x => 2*C.spatialError x*(D x)^2-C.pressureError x*(P x)^2/2
    let frozen := fun x => -w x*(Q x)^2+(w x+2*W 2 x)*(D x)^2-V x*(P x)^2/2-R x
    IntervalIntegrable (fun x => g x-frozen x) volume l u ∧
      (∫ x in l..u, g x-frozen x) = ∫ x in l..u, R x := by
  dsimp only
  let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
  let U := C.velocity
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
  let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
  let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
  let D := deriv P
  let Q := deriv D
  let W := fun j => iteratedDeriv j w
  let g := fun x => -Q x*(w x*Q x+2*W 1 x*D x+W 2 x*P x)+
    D x*(w x*D x+W 1 x*P x)-U x*w x*P x*D x+wt x*(P x)^2/2
  let J := fun x => -w x*(Q x)^2+(w x+2*W 2 x)*(D x)^2-V x*(P x)^2/2
  let R := fun x => 2*C.spatialError x*(D x)^2-C.pressureError x*(P x)^2/2
  let frozen := fun x => J x-R x
  obtain ⟨hI,hEQ⟩ := physicalTwoFlankWeight_weak_clamped_form φ hφ r hr hK r₀ r₁ ht
    l u P hP hPac hDac hl hu hDl hDu
  have hI' : IntervalIntegrable (fun x => g x-J x) volume l u := hI
  have hEQ' : (∫ x in l..u, g x-J x) = 0 := hEQ
  obtain ⟨he₂,he₀⟩ := physicalFlankReferenceCoefficients_continuousOn φ hφ r hr hK r₀ r₁ ht hlu
  have hPC : ContinuousOn P (Icc l u) := hP.continuous.continuousOn
  have hD : ContinuousOn D (Icc l u) := by
    simpa only [uIcc_of_le hlu] using hDac.continuousOn
  have hR : IntervalIntegrable R volume l u :=
    (((continuousOn_const.mul he₂).mul (hD.pow 2)).sub
        ((he₀.mul (hPC.pow 2)).div_const 2)).intervalIntegrable_of_Icc hlu
  have hident : (fun x => g x-frozen x) = fun x => (g x-J x)+R x := by
    funext x
    change g x-(J x-R x) = _
    ring
  change IntervalIntegrable (fun x => g x-frozen x) volume l u ∧
    (∫ x in l..u, g x-frozen x) = ∫ x in l..u, R x
  rw [hident]
  exact ⟨hI'.add hR,by rw [intervalIntegral.integral_add hI' hR,hEQ',zero_add]⟩


end KS.Stability
