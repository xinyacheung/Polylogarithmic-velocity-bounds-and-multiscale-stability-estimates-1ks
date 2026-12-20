import KS.Stability.PhysicalSpace.FlankUniformWeakFrozenRates
import KS.Stability.Reverse.JointActualFrozenCoefficients
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- On each true weak shoulder point the signed frozen density retains the
full coercive curvature, using only the actual velocity derivatives. -/
theorem reverse_joint_actual_weak_shoulder {r₀ r₁ C_U : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) (cp : 0≤C_U) :
    ∃ B₂ B₀ : ℝ,0≤B₂ ∧ 0≤B₀ ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ)
      (hr : 0<r) (K : ℝ) (_hK : 1≤K) (t x : ℝ),
      let U := physicalKSHeightSlope φ hφ t
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      let wt := deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
      let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
      let V := iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt
      (∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j U x|≤C_U*K^(1+(j:ℝ)/3)) →
      ∀ f g z : ℝ,-w x*z^2+(w x+2*iteratedDeriv 2 w x)*g^2-V*f^2/2-
        (2*C.spatialError x*g^2-C.pressureError x*f^2/2) ≤
        -(min (1-3*r₁^4/20) (17/20))*z^2+(1+2*B₂*K^(2/3:ℝ))*g^2+(B₀*K^(4/3:ℝ)/2)*f^2 := by
  obtain ⟨B₂,B₀,b₂,b₀,P⟩ := physicalTwoFlank_uniform_weak_frozen_rates h₀ h₁ hPos cp
  refine ⟨B₂,B₀,b₂,b₀,?_⟩
  intro φ hφ r hr K hK t x U w wt C V weak f g z
  let v := (U x-physicalTwoFlankCenter φ hφ r hr t x)/physicalTwoFlankAmplitude φ hφ r hr K t x
  let F := fun j => iteratedDeriv j (flankReferenceProfile r₀ r₁) v
  let J := fun j => iteratedDeriv j U x/physicalTwoFlankAmplitude φ hφ r hr K t x
  let W₂ := F 1*J 2+F 2*(J 1)^2
  let W₄ := F 1*J 4+4*F 2*J 1*J 3+3*F 2*(J 2)^2+6*F 3*(J 1)^2*J 2+F 4*(J 1)^4
  let T := W₄+W₂-w x*deriv U x+F 1*(J 4+J 2)
  have prices := P φ hφ r hr K hK (t:=t) x weak
  change |W₂|≤B₂*K^(2/3:ℝ) ∧ |T|≤B₀*K^(4/3:ℝ) at prices
  have sp : C.spatialError x=iteratedDeriv 2 w x-W₂ := rfl
  have pp : C.pressureError x=V-T := rfl
  obtain ⟨_,wl,wu⟩ := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x
  change min (1-3*r₁^4/20) (17/20)≤w x at wl
  change w x≤1 at wu
  rw [sp,pp]
  nlinarith only [mul_le_mul_of_nonneg_right wl (sq_nonneg z),mul_le_mul_of_nonneg_right wu (sq_nonneg g),
    mul_le_mul_of_nonneg_right ((le_abs_self W₂).trans prices.1) (sq_nonneg g),
    mul_le_mul_of_nonneg_right ((neg_le_abs T).trans prices.2) (sq_nonneg f)]
end KS.Stability
