import KS.Stability.PhysicalSpace.LinearizedHeightEnergyRectangleTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- Pair the actual cut right-hand side in space. The compensated residual
is kept as a pairing with Q, while the actual material coefficient retains
the chord term and the squared gap slope with their negative signs. -/
theorem IsPhysicalLinearizedHeight.regularized_cutoff_space_pairing
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hρ : HasCompactSupport (ρ : ℝ → ℂ)) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (a₀ c₀ : TimeInterval T) (hac₀ : (a₀ : ℝ) ≤ c₀)
    {h θ l r : ℝ} (hh : 0 < h) (hlr : l ≤ r)
    (hl : χ l = 0) (hr : χ r = 0) (hdl : deriv χ l = 0) (hdr : deriv χ r = 0) :
    let a := (s : ℝ) + (a₀ : ℝ)
    let c := (s : ℝ) + (c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let Δ := physicalKSHeightGap φ₀ hφ h
    let U := physicalKSHeightSlope φ₀ hφ
    let κ := centeredLinearizedHeightKernel ρ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
    ∀ᵐ t : ℝ, t ∈ Ioo a c →
      let W := fun x => χ x * V t x
      let Y := fun x => Real.exp (-b t x) * W x
      let Q := fun x => Real.exp (-b t x) * Y x
      let A := deriv (b t)
      let M := fun x => (θ / 2) *
        (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t,x) +
          physicalKSFootGeometry φ₀ hφ h hac (t,x) + (deriv (Δ t) x)^2/2)
      let S := fun x => χ x * (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t-s)).re
      let L := fun x => -(iteratedDeriv 4 W x) - iteratedDeriv 2 W x
      let R := fun x => S x - (L x - U t x * deriv W x)
      let F := fun x => Q x * S x + (U t x * A x - M x) * (Y x)^2
      IntervalIntegrable F volume l r →
      (∫ x in l..r, F x) =
        (∫ x in l..r, -((deriv (deriv Y) x + A x^2 * Y x)^2) +
          (2 * A x * deriv Y x + deriv A x * Y x)^2 + deriv Y x^2 - (A x * Y x)^2) +
        (∫ x in l..r, (deriv (U t) x / 2 - M x) * (Y x)^2) +
        (∫ x in l..r, Q x * R x) := by
  dsimp only
  let a := (s : ℝ) + (a₀ : ℝ)
  let c := (s : ℝ) + (c₀ : ℝ)
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let Δ := physicalKSHeightGap φ₀ hφ h
  let U := physicalKSHeightSlope φ₀ hφ
  let κ := centeredLinearizedHeightKernel ρ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
  have hm := Measure.ae_ae_of_ae_prod (physicalKSHeightWeight_material_ae φ₀ hφ (θ := θ) hh ha hac)
  filter_upwards [physicalKSHeightWeight_ae_H1_form φ₀ hφ (θ := θ) hh ha hac, hm] with t ht htM
  intro htm
  let W := fun x => χ x * V t x
  let Y := fun x => Real.exp (-b t x) * W x
  let Q := fun x => Real.exp (-b t x) * Y x
  let A := deriv (b t)
  let Mfull := fun t x => (θ / 2) *
    (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t,x) +
      physicalKSFootGeometry φ₀ hφ h hac (t,x) + (deriv (Δ t) x)^2/2)
  let M := Mfull t
  let S := fun x => χ x * (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t-s)).re
  let L := fun x => -(iteratedDeriv 4 W x) - iteratedDeriv 2 W x
  let R := fun x => S x - (L x - U t x * deriv W x)
  let F := fun x => Q x * S x + (U t x * A x - M x) * (Y x)^2
  let B := fun x => (-(U t x) * deriv W x) * Q x
  let D := fun x => (U t x * A x - M x) * (Y x)^2
  let E := fun x => Q x * R x
  let N := fun x => L x * Q x
  let J := fun x => (deriv (U t) x / 2 - U t x * A x) * (Y x)^2
  let Fm := fun x => (deriv (U t) x / 2 - M x) * (Y x)^2
  let H := fun x => -((deriv (deriv Y) x + A x^2 * Y x)^2) +
    (2 * A x * deriv Y x + deriv A x * Y x)^2 + deriv Y x^2 - (A x * Y x)^2
  change IntervalIntegrable F volume l r → _
  intro hF
  change (∫ x in l..r, F x) = (∫ x in l..r, H x) + (∫ x in l..r, Fm x) + ∫ x in l..r, E x
  have htt : 0 < t := ha.trans htm.1
  let v : TimeInterval T := ⟨t - s, by linarith only [htm.1, a₀.property.1],
    by linarith only [htm.2, c₀.property.2]⟩
  have hv : (s : ℝ) + (v : ℝ) = t := add_sub_cancel (s : ℝ) t
  have hV : ContDiff ℝ 4 (V t) :=
    hv ▸ hP.regularizedValue_contDiff_four φ₀ hφ s T P₀ P ρ hρ v
  have hW : ContDiff ℝ 4 W := hχ.mul hV
  obtain ⟨_, hb, hA⟩ := physicalKSHeightWeight_first_weak_derivative φ₀ hφ (θ := θ) hh htt
  have hExp : Continuous (fun x => Real.exp (-b t x)) := Real.continuous_exp.comp hb.continuous.neg
  have hY : Continuous Y := hExp.mul hW.continuous
  have hQ : Continuous Q := hExp.mul hY
  have hPhys := (globalHeightRepresentativeTime_spatial_and_timePDE φ₀ hφ t htt).1
  have hPhys₁ : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ₀ hφ t x)) := hPhys.deriv'
  have hU₁ : ContDiff ℝ 1 (U t) := by
    unfold U physicalKSHeightSlope
    rw [iteratedDeriv_one]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hPhys₁.of_le (by norm_num)))
  have hU := hU₁.continuous
  have hU' := (hU₁.continuous_deriv (by norm_num))
  have hW₁ : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hNi : IntervalIntegrable N volume l r :=
    (((ContDiff.continuous_iteratedDeriv 4 hW (by norm_num)).neg.sub
      (ContDiff.continuous_iteratedDeriv 2 hW (by norm_num))).mul hQ).intervalIntegrable _ _
  have hBi : IntervalIntegrable B volume l r :=
    ((hU.neg.mul (hW₁.continuous_deriv (by norm_num))).mul
      hQ).intervalIntegrable _ _
  have hJi : IntervalIntegrable J volume l r :=
    (((hU'.div_const 2).sub (hU.mul hA.continuous)).mul (hY.pow 2)).intervalIntegrable _ _
  let rect := Icc a c ×ˢ Icc l r
  obtain ⟨_, hu, hd, he, hec, hgeom⟩ := physicalKSHeightGap_rectangle_fields φ₀ hφ
    (c := l) (d := r) hh ha hac
  have hMb : BoundedMeasurableOnRect rect (Function.uncurry Mfull) := by
    have hg := BoundedMeasurableOnRect.add
      ((he.sub hec).add hgeom)
      ((hd.mul hd).mul (BoundedMeasurableOnRect.const (1/2)))
    exact ((BoundedMeasurableOnRect.const (θ/2)).mul hg).congr (by
      rintro ⟨τ,y⟩ hz
      dsimp [Mfull, Function.uncurry]
      ring)
  have hMi : IntervalIntegrable M volume l r :=
    hMb.intervalIntegrable_slice hlr (fun x hx => ⟨⟨htm.1.le, htm.2.le⟩, hx⟩)
  have hC : IntervalIntegrable (fun x => U t x * A x) volume l r :=
    (hU.mul hA.continuous).intervalIntegrable _ _
  have hDi : IntervalIntegrable D volume l r :=
    (hC.sub hMi).mul_continuousOn (hY.pow 2).continuousOn
  have hFsplit : F = fun x => (N x + B x + D x) + E x := by
    funext x
    dsimp only [F, N, B, D, E, R]
    ring
  have hEi : IntervalIntegrable E volume l r := by
    have heq : E = fun x => F x - (N x+B x+D x) := by
      funext x
      rw [congrFun hFsplit x]
      ring
    rw [heq]
    exact hF.sub ((hNi.add hBi).add hDi)
  have hTransport : (∫ x in l..r, B x) = ∫ x in l..r, J x := by
    apply physicalKSHeightWeight_transport_conjugation φ₀ hφ (θ := θ) hh htt W
      (hW.of_le (by norm_num)) l r
    · simp [W, hl]
    · simp [W, hr]
  have hMaterial : (∫ x in l..r, (deriv (U t) x / 2 -
      (deriv (fun v => b v x) t + U t x * A x)) * (Y x)^2) = ∫ x in l..r, Fm x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [htM] with x hx _
    have he := hx htm
    change deriv (fun v => b v x) t + U t x * A x = M x at he
    rw [he]
  have hW₀ (x : ℝ) (hx : χ x = 0) : W x = 0 := by simp only [W, hx, zero_mul]
  have hWder (x : ℝ) (hx : χ x = 0) (hdx : deriv χ x = 0) : deriv W x = 0 := by
    have hc := (hχ.differentiable (by norm_num) x).hasDerivAt
    have hv := (hV.differentiable (by norm_num) x).hasDerivAt
    simpa only [W, hx, hdx, zero_mul, zero_add] using (hc.fun_mul hv).deriv
  have hbook := ht htm W hW l r (hW₀ l hl) (hW₀ r hr) (hWder l hl hdl) (hWder r hr hdr)
  have h₂ : iteratedDeriv 2 W = deriv (deriv W) := by
    change iteratedDeriv (1+1) W = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h₄ : iteratedDeriv 4 W = deriv (deriv (deriv (deriv W))) := by
    change iteratedDeriv (3+1) W = _
    rw [iteratedDeriv_succ, show iteratedDeriv 3 W = deriv (iteratedDeriv 2 W) from iteratedDeriv_succ, h₂]
  dsimp only at hbook
  rw [← h₄, ← h₂] at hbook
  have hWhole : (∫ x in l..r, N x) + (∫ x in l..r, Fm x) =
      (∫ x in l..r, H x) + (∫ x in l..r, Fm x) := by
    change (∫ x in l..r, N x) + (∫ x in l..r, (deriv (U t) x / 2 -
        (deriv (fun v => b v x) t + U t x * A x)) * (Y x)^2) =
      (∫ x in l..r, H x) + (∫ x in l..r, Fm x) at hbook
    rwa [hMaterial] at hbook
  have hJD : (∫ x in l..r, J x) + (∫ x in l..r, D x) = ∫ x in l..r, Fm x := by
    rw [← intervalIntegral.integral_add hJi hDi]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [J, D, Fm]; ring
  rw [hFsplit, intervalIntegral.integral_add ((hNi.add hBi).add hDi) hEi,
    intervalIntegral.integral_add (hNi.add hBi) hDi,
    intervalIntegral.integral_add hNi hBi, hTransport]
  linear_combination hWhole + hJD


end KS.Stability
