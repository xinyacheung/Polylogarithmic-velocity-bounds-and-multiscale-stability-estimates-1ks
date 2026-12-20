import KS.Stability.DeepWings.ActualShapeClockFitsCore
import KS.Stability.SeparatedScales.ReceiverShapeClockLog

open Set Filter MeasureTheory SchwartzMap
open scoped Topology

namespace KS.Stability

/-- On the complement of the physical shape clock, consume the actual
cut-off curvature threshold at the same minimizing phase. The shape-clock
exponent and the loss in the measured jump are independent. -/
theorem separated_scale_receiver_shape_clock_raw :
    ∃ B ≥ 1,∀ {θ q C P₀ T : ℝ},0<θ → 0<q → q<3*θ → 1≤C → 0≤P₀ → 0≤T →
    ∃ Bfit : ℝ,0≤Bfit ∧ ∀ᶠ V : ℝ in atTop,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
      {p s a b u v r t k ξ m κ J Z : ℝ},
    1≤V → 3*θ≤κ → 0<r → r^2≤1 → 0<a-4*r^4 →
    (∀ τ∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
      |physicalKSGalileanVelocity φ hφ p s τ z|≤(r^3)⁻¹) →
    t∈Icc a b → 0<k → V^(-3*θ)≤J*k^3*r^3 →
    0≤J → 0≤Z → B*J^3+Z≤C →
    ∀ (Φ χ ψ : ℝ→ℝ),ContDiff ℝ 6 Φ → Continuous χ → HasCompactSupport χ →
    (∀ x,χ x∈Icc (0:ℝ) 1) →
    (∀ y, |Φ y|≤Z ∧ |deriv Φ y|≤Z ∧ |iteratedDeriv 6 Φ y|≤Z) →
    Integrable (deriv Φ) → Integrable (fun x => |x| * |deriv Φ x|) → (∫ x,|x| * |deriv Φ x|)≤P₀ →
    Tendsto Φ atBot (𝓝 1) → Tendsto Φ atTop (𝓝 (-1)) →
    let U := physicalKSHeightSlope φ hφ t
    let R := fun x => U x-m-k^3*Φ (k*(x-ξ))
    let P := fun Y => ∫ x,χ x*(U x-m-k^3*Φ (k*(x-Y)))^2
    let loc := fun y => ξ+k⁻¹*y
    let τ := V^(-3*θ)
    let L := τ⁻¹^2
    let _f := fun y => (U (loc y)-m)/k^3-Φ y
    (∀ Y,P ξ≤P Y) → (∀ y,|y|≤L → χ (loc y)=1) →
    (∀ x∈Ioo (ξ-L/k) (ξ+L/k), ψ x=1) →
    (∀ y, |y|≤L ∨ χ (loc y)≠0 → |U (loc y)-m|/k^3+Z≤C/τ) →
    (∫ x in {x : ℝ | L < |x|}, |deriv Φ x|)≤min 1 (T*τ^2) →
    (∀ y∈Icc (-L) L, loc y-p*(t-s)∈Icc u v) →
    (∫ x in (ξ-L/k)..(ξ+L/k),(deriv (deriv (ψ*R)) x)^2)≤(k^3)^3*V^(-30*κ) →
    ∀ x∈Icc (ξ-Real.log V/k) (ξ+Real.log V/k),let y:=k*(x-ξ)
      |(U x-m)/k^3-Φ y|≤Bfit*V^(-q) ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
        |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ y|≤Bfit*V^(-q) := by
  obtain ⟨B,hB,native⟩:=actual_deep_wing_shape_clock_fits_core
  refine ⟨B,hB,?_⟩
  intro θ q C P₀ T th qp tg c1 p0 t0
  obtain ⟨Bfit,bp,applyLog⟩:=separated_scale_receiver_shape_clock_log th qp tg (zero_le_one.trans c1) p0 t0
  refine ⟨Bfit,bp,?_⟩
  filter_upwards [applyLog] with V convertLog
  intro φ hφ p s a b u v r t k ξ m κ J Z V1 kc rp r1 age cap ht kp precision Jp Zp Cbig Φ χ ψ cΦ cχ compact range value dI mI moment left right U R objective loc τ L best plateau flat magnitude tail room cost
  obtain ⟨low,high⟩:=native V1 kc th rp r1 age cap ht kp precision Jp Zp c1 Cbig Φ χ ψ cΦ cχ compact range value dI mI left right best plateau flat magnitude tail room cost
  have tp : 0<t:=by linarith only [ht.1,age,pow_nonneg rp.le 4]
  exact convertLog tp kp Φ (cΦ.of_le (by norm_num)) moment low high

end KS.Stability


