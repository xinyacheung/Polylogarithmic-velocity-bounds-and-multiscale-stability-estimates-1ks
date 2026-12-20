import KS.Stability.Reverse.JointPureReferenceDefect
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The actual signed frozen multiplier slots are continuous. Their physical fourth-order
combination cancels the real material residual before comparison to the true wave. -/
theorem reverse_joint_actual_frozen_coefficients (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : 0<r) {K : ℝ} (hK : 0<K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0<t) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let U := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let D := fun x => -(w x+2*(iteratedDeriv 2 w x-C.spatialError x))
    let P := fun x => (V x-C.pressureError x)/2
    Continuous w ∧ Continuous D ∧ Continuous P ∧ ∀ x f d z : ℝ,
      -w x*z^2+(w x+2*iteratedDeriv 2 w x)*d^2-V x*f^2/2-
        (2*C.spatialError x*d^2-C.pressureError x*f^2/2)= -(w x*z^2+D x*d^2+P x*f^2) := by
  intro w U wt C V D P
  have cw := physicalTwoFlankWeight_space_contDiff_four φ hφ r hr hK r₀ r₁ ht
  have cu := physicalKSHeightSlope_space_contDiff_four φ hφ ht
  have glob (f : ℝ → ℝ) (H : ∀ a b : ℝ,a≤b → ContinuousOn f (Icc a b)) : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => (H (x-1) (x+1) (by linarith)).continuousAt ?_
    exact Icc_mem_nhds (by linarith) (by linarith)
  have c₂ : Continuous C.spatialError := glob _ (fun _ _ h => (physicalFlankReferenceCoefficients_continuousOn φ hφ r hr hK r₀ r₁ ht h).1)
  have c₀ : Continuous C.pressureError := glob _ (fun _ _ h => (physicalFlankReferenceCoefficients_continuousOn φ hφ r hr hK r₀ r₁ ht h).2)
  have ct : Continuous wt := by
    apply glob; intro l u h
    have H := (physicalTwoFlankWeight_joint_time_field φ hφ r hr hK r₀ r₁ ht (le_refl t) h).2
    have hMap : MapsTo (fun x : ℝ => (t,x)) (Icc l u) (Icc t t ×ˢ Icc l u) := fun x hx => ⟨⟨le_rfl,le_rfl⟩,hx⟩
    change ContinuousOn ((fun z : ℝ × ℝ => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s z.2) z.1) ∘ (fun x : ℝ => (t,x))) (Icc l u)
    exact H.comp (continuous_const.prodMk continuous_id).continuousOn hMap
  have cW₂ := cw.continuous_iteratedDeriv 2 (by decide)
  have cW₄ := cw.continuous_iteratedDeriv 4 (by decide)
  have cV : Continuous V := (((cW₄.add cW₂).sub ((cw.mul cu).continuous_deriv (by decide))).sub ct)
  refine ⟨cw.continuous,(cw.continuous.add (continuous_const.mul (cW₂.sub c₂))).neg,(cV.sub c₀).div_const 2,?_⟩
  intro x f d z; dsimp only [D,P]; ring
end KS.Stability
