import KS.Stability.Clamped.DaviesGenerator
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedContinuity
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionDrift
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffSource

open Set MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Weighted generator inequality for the cut convolution of the genuine
weak solution. Both residuals keep their signs and the same weight. -/
theorem davies_physical_slice (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ x, (ρ x).im = 0)
    (t : TimeInterval T) (ht : 0 < (t : ℝ)) (w χ : ℝ → ℝ)
    (hw : ContDiff ℝ 4 w) (hχ : ContDiff ℝ 4 χ) {a b L K B : ℝ}
    (hab : a ≤ b) (hK : 0 < K) (ha : χ a = 0) (hb : χ b = 0)
    (ha' : deriv χ a = 0) (hb' : deriv χ b = 0)
    (hp : ∀ x ∈ Icc a b, 0 ≤ w x) (hL : ∀ x ∈ Icc a b, |deriv w x| ≤ L*w x)
    (hk : ∀ x ∈ Icc a b, w x+2*iteratedDeriv 2 w x ≤ K*w x)
    (hB : ∀ x ∈ Icc a b, deriv (w*physicalKSHeightSlope φ hφ ((s : ℝ)+t)) x
      -iteratedDeriv 4 w x-iteratedDeriv 2 w x ≤ 2*B*w x) :
    let τ := (s : ℝ)+(t : ℝ)
    let κ := centeredLinearizedHeightKernel ρ
    let V := linearizedHeightRegularizedValue φ hφ s T p P κ τ
    let U := physicalKSHeightSlope φ hφ τ
    let Y := fun x => χ x*V x
    let S := fun x => χ x*(linearizedHeightWeakRHS φ hφ s T P (κ x) t).re
    let E := fun x => linearizedHeightCutoffSource χ V U x +
      χ x*centeredLinearizedHeightDriftError ρ U (fun y => (h1D1 (P t) y).re) x
    (∫ x in a..b, w x*Y x*S x)+(∫ x in a..b, w x*(iteratedDeriv 2 Y x)^2)/2 ≤
      (K*(2*K+L^2)+B)*(∫ x in a..b, w x*(Y x)^2) + ∫ x in a..b, w x*Y x*E x := by
  intro τ κ V U Y S E
  let G := fun x => -iteratedDeriv 4 Y x-iteratedDeriv 2 Y x-U x*deriv Y x
  have hV : ContDiff ℝ 4 V := hP.regularizedValue_contDiff_four φ hφ s T p P ρ hc t
  have hY : ContDiff ℝ 4 Y := hχ.mul hV
  have hτ : 0 < τ := add_pos_of_pos_of_nonneg hs t.property.1
  have hφ₄ := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ τ hτ).1
  have hφ₃ : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ hφ τ x)) := hφ₄.deriv'
  have hU : ContDiff ℝ 1 U := by
    unfold U physicalKSHeightSlope
    rw [iteratedDeriv_one]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hφ₃.of_le (by decide)))
  have hG : Continuous G := ((hY.continuous_iteratedDeriv 4 (by decide)).neg.sub
    (hY.continuous_iteratedDeriv 2 (by decide))).sub (hU.continuous.mul (hY.continuous_deriv (by decide)))
  have Hx (x : ℝ) : S x = G x+E x := by
    have H := hP.regularized_RHS_with_drift_error φ hφ s T hs p P ρ hc hr t x
    have H' := linearizedHeightCutoffSource_eq χ V U hχ hV x
    change χ x * _ = G x+linearizedHeightCutoffSource χ V U x at H'
    dsimp only [S,E]
    rw [H,mul_add,H']
    ring
  have htT : timeNNReal t ≤ T := t.property.2
  have Hs := (hP.regularized_kernel_joint_continuity φ hφ s T (timeNNReal t) hs ht htT p P ρ hc hr hab).2
  have hS : ContinuousOn S (Icc a b) := by
    have H := Hs.comp (f := fun x : ℝ => (τ,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨le_rfl,add_le_add_right t.property.2 _⟩,hx⟩)
    simpa [S,κ,τ,Pi.mul_def,Function.comp_def] using hχ.continuous.continuousOn.mul H
  have he : ContinuousOn E (Icc a b) :=
    (hS.sub hG.continuousOn).congr (fun x _ => by change E x = S x - G x; rw [Hx]; ring)
  have heI : IntervalIntegrable (fun x => w x*Y x*E x) volume a b :=
    ((hw.continuous.mul hY.continuous).continuousOn.mul he).intervalIntegrable_of_Icc hab
  have hgI := ((hw.continuous.mul hY.continuous).mul hG).intervalIntegrable (μ := volume) a b
  have H (x : ℝ) : w x*Y x*S x = w x*Y x*G x+w x*Y x*E x := by rw [Hx,mul_add]
  have hzero (x) (hx : χ x = 0) (hx' : deriv χ x = 0) : deriv Y x = 0 := by
    rw [show deriv Y x = _ from (((hχ.differentiable (by decide) x).hasDerivAt).fun_mul
      ((hV.differentiable (by decide) x).hasDerivAt)).deriv,hx,hx']; ring
  have H' := davies_generator w Y U hw hY hU hab hK (by simp [Y,ha]) (by simp [Y,hb])
    (hzero a ha ha') (hzero b hb hb') hp hL hk hB
  simp_rw [H]
  rw [intervalIntegral.integral_add (f := fun x => w x*Y x*G x) hgI heI]
  change (∫ x in a..b, w x*Y x*G x) + _ ≤ _ at H'
  linarith only [H']

end KS.Stability