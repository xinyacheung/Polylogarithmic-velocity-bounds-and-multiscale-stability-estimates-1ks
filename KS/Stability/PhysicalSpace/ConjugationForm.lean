import KS.Stability.Estimates.HeightConjugationForm
import KS.Stability.Estimates.GapWeakMaterial

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- The actual weighted material term for H1, including the contact set. -/
theorem physicalKSHeightWeight_material_ae (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ a c : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) :
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let Δ := physicalKSHeightGap φ₀ hφ h
    let U := physicalKSHeightSlope φ₀ hφ
    ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)), z.1 ∈ Ioo a c →
      deriv (fun s => b s z.2) z.1 + U z.1 z.2 * deriv (b z.1) z.2 =
        (θ / 2) * (physicalKSHeightLinearTerm φ₀ hφ z.1 z.2 -
          physicalKSFootError φ₀ hφ h hac z + physicalKSFootGeometry φ₀ hφ h hac z +
            (deriv (Δ z.1) z.2) ^ 2 / 2) := by
  dsimp only
  filter_upwards [physicalKSHeightGap_material_ae_prod φ₀ hφ hh ha hac,
    physicalKSHeightGap_ae_prod_time_differentiable φ₀ hφ hh ha hac] with z hz hdiff
  intro ht
  have hD (x : ℝ) : HasDerivAt (physicalKSHeightGap φ₀ hφ h z.1)
      (physicalKSHeightSlope φ₀ hφ z.1 x - deriv
        (twoFootEnvelope (physicalKSHeight φ₀ hφ z.1) h) x) x := by
    obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ (ha.trans ht.1) (le_refl z.1)
    have hU (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ (ha.trans ht.1) y).1
    have hc := twoFootEnvelope_differentiable hh (hL z.1 ⟨le_rfl, le_rfl⟩) hU
    exact (hU x).fun_sub (hc x).hasDerivAt
  have hbt : deriv (fun s => physicalKSHeightWeight φ₀ hφ h θ s z.2) z.1 =
      (θ / 2) * deriv (fun s => physicalKSHeightGap φ₀ hφ h s z.2) z.1 :=
    (((hdiff ht).hasDerivAt).const_mul (θ / 2)).deriv
  have hbx : deriv (physicalKSHeightWeight φ₀ hφ h θ z.1) z.2 =
      (θ / 2) * deriv (physicalKSHeightGap φ₀ hφ h z.1) z.2 :=
    (((hD z.2).differentiableAt.hasDerivAt).const_mul (θ / 2)).deriv
  rw [hbt, hbx]
  nlinarith only [congrArg (fun v : ℝ => (θ / 2) * v) (hz ht)]

/-- Instantiation of the exact spatial H1 form with the true KS height weight. -/
theorem physicalKSHeightWeight_spatial_conjugation (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (P : ℝ → ℝ) (hP : ContDiff ℝ 4 P)
    (a c : ℝ) (ha : P a = 0) (hc : P c = 0) (hda : deriv P a = 0) (hdc : deriv P c = 0) :
    let b := physicalKSHeightWeight φ₀ hφ h θ t
    let Y := fun x => Real.exp (-b x) * P x
    let A := deriv b
    let Q := fun x => Real.exp (-b x) * Y x
    let P₂ := deriv (deriv P)
    let P₄ := deriv (deriv P₂)
    (∫ x in a..c, (-(P₄ x) - P₂ x) * Q x) =
      ∫ x in a..c, -((deriv (deriv Y) x + A x ^ 2 * Y x) ^ 2) +
        (2 * A x * deriv Y x + deriv A x * Y x) ^ 2 +
        deriv Y x ^ 2 - (A x * Y x) ^ 2 := by
  obtain ⟨_, hb, hA⟩ := physicalKSHeightWeight_first_weak_derivative φ₀ hφ (θ := θ) hh ht
  exact weak_conjugation_spatial_integral hb hA hP a c ha hc hda hdc

/-- The conservative spatial integration of the transport term in H1. -/
theorem weak_conjugation_transport_integral {b P U : ℝ → ℝ} {K : ℝ≥0}
    (hb : Differentiable ℝ b) (hA : LipschitzWith K (deriv b))
    (hP : ContDiff ℝ 1 P) (hU : ContDiff ℝ 1 U) (a c : ℝ)
    (ha : P a = 0) (hc : P c = 0) :
    let Y := fun x => Real.exp (-b x) * P x
    let Q := fun x => Real.exp (-b x) * Y x
    (∫ x in a..c, (-U x * deriv P x) * Q x) =
      ∫ x in a..c, (deriv U x / 2 - U x * deriv b x) * (Y x) ^ 2 := by
  dsimp only
  let Y := fun x => Real.exp (-b x) * P x
  let Q := fun x => Real.exp (-b x) * Y x
  let Z := fun x => (Y x) ^ 2 / 2
  have hb₁ : ContDiff ℝ 1 b := contDiff_one_iff_deriv.mpr ⟨hb, hA.continuous⟩
  have hY₁ : ContDiff ℝ 1 Y := (Real.contDiff_exp.comp hb₁.neg).mul hP
  have hY := hY₁.differentiable (by norm_num)
  have hZ₁ : ContDiff ℝ 1 Z := (hY₁.pow 2).div_const 2
  have hz0a : Z a = 0 := by simp [Z, Y, ha]
  have hz0c : Z c = 0 := by simp [Z, Y, hc]
  have huac := hU.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  have hzac := hZ₁.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  have hparts := huac.integral_mul_deriv_eq_deriv_mul hzac
  simp only [hz0a, hz0c, mul_zero, sub_self, zero_sub] at hparts
  have hPexp : (fun x => Real.exp (b x) * Y x) = P := by
    funext x
    dsimp [Y]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hpoint (x : ℝ) : (-U x * deriv P x) * Q x =
      -(U x * deriv Z x) - U x * deriv b x * (Y x) ^ 2 := by
    have hp := (derivative_exp_weight_mul (s := 1) (hb x).hasDerivAt (hY x).hasDerivAt).deriv
    simp only [one_mul] at hp
    rw [hPexp] at hp
    have hz : deriv Z x = Y x * deriv Y x := by
      have hh := (((hY x).hasDerivAt.pow 2).div_const 2).deriv
      change deriv Z x = _ at hh
      linarith only [hh]
    rw [hp, hz]
    have hprod : Real.exp (b x) * Real.exp (-b x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp [Q]
    calc
      _ = (Real.exp (b x) * Real.exp (-b x)) * (-U x * ((deriv Y x + deriv b x * Y x) * Y x)) := by ring
      _ = _ := by rw [hprod]; ring
  have h₁ : IntervalIntegrable (fun x => U x * deriv Z x) volume a c :=
    hzac.intervalIntegrable_deriv.continuousOn_mul huac.continuousOn
  have h₂ : IntervalIntegrable (fun x => U x * deriv b x * (Y x) ^ 2) volume a c :=
    ((hU.continuous.mul hA.continuous).mul (hY₁.continuous.pow 2)).intervalIntegrable a c
  have h₃ : IntervalIntegrable (fun x => deriv U x * Z x) volume a c :=
    huac.intervalIntegrable_deriv.mul_continuousOn hzac.continuousOn
  have hinsub : (∫ x in a..c, -(U x * deriv Z x) - U x * deriv b x * (Y x) ^ 2) =
      (∫ x in a..c, -(U x * deriv Z x)) - ∫ x in a..c, U x * deriv b x * (Y x) ^ 2 :=
    intervalIntegral.integral_sub h₁.neg h₂
  have hneg : (∫ x in a..c, -(U x * deriv Z x)) = -(∫ x in a..c, U x * deriv Z x) :=
    intervalIntegral.integral_neg
  have hout : (∫ x in a..c, deriv U x * Z x - U x * deriv b x * (Y x) ^ 2) =
      (∫ x in a..c, deriv U x * Z x) - ∫ x in a..c, U x * deriv b x * (Y x) ^ 2 :=
    intervalIntegral.integral_sub h₃ h₂
  calc
    _ = ∫ x in a..c, -(U x * deriv Z x) - U x * deriv b x * (Y x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ => hpoint x
    _ = (∫ x in a..c, deriv U x * Z x) - ∫ x in a..c, U x * deriv b x * (Y x) ^ 2 := by
      rw [hinsub, hneg, hparts]
      ring
    _ = _ := by
      rw [← hout]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [Z]
      ring

/-- Instantiation of the transport pairing on the same true background and height weight. -/
theorem physicalKSHeightWeight_transport_conjugation (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (P : ℝ → ℝ) (hP : ContDiff ℝ 1 P)
    (a c : ℝ) (ha : P a = 0) (hc : P c = 0) :
    let b := physicalKSHeightWeight φ₀ hφ h θ t
    let U := physicalKSHeightSlope φ₀ hφ t
    let Y := fun x => Real.exp (-b x) * P x
    let Q := fun x => Real.exp (-b x) * Y x
    (∫ x in a..c, (-U x * deriv P x) * Q x) =
      ∫ x in a..c, (deriv U x / 2 - U x * deriv b x) * (Y x) ^ 2 := by
  obtain ⟨_, hb, hA⟩ := physicalKSHeightWeight_first_weak_derivative φ₀ hφ (θ := θ) hh ht
  have hF := (globalHeightRepresentativeTime_spatial_and_timePDE φ₀ hφ t ht).1
  have hF₁ : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ₀ hφ t x)) := hF.deriv'
  have hU₀ : ContDiff ℝ 1 (physicalKSHeightSlope φ₀ hφ t) := by
    unfold physicalKSHeightSlope
    rw [iteratedDeriv_one]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hF₁.of_le (by norm_num)))
  exact weak_conjugation_transport_integral hb hA hP hU₀ a c ha hc

/-- For almost every physical time, the spatial weak energy and the true material potential
have the exact H1 form for each smooth spatial tangent with vanishing side traces. -/
theorem physicalKSHeightWeight_ae_H1_form (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ a c : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) :
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let Δ := physicalKSHeightGap φ₀ hφ h
    let U := physicalKSHeightSlope φ₀ hφ
    ∀ᵐ t : ℝ, t ∈ Ioo a c →
      ∀ (P : ℝ → ℝ), ContDiff ℝ 4 P → ∀ l r : ℝ,
      P l = 0 → P r = 0 → deriv P l = 0 → deriv P r = 0 →
      let Y := fun x => Real.exp (-b t x) * P x
      let Q := fun x => Real.exp (-b t x) * Y x
      let A := deriv (b t)
      let P₂ := deriv (deriv P)
      let P₄ := deriv (deriv P₂)
      (∫ x in l..r, (-(P₄ x) - P₂ x) * Q x) +
        (∫ x in l..r, (deriv (U t) x / 2 -
           (deriv (fun s => b s x) t + U t x * A x)) * Y x ^ 2) =
      (∫ x in l..r, -((deriv (deriv Y) x + A x ^ 2 * Y x) ^ 2) +
        (2 * A x * deriv Y x + deriv A x * Y x) ^ 2 + deriv Y x ^ 2 - (A x * Y x) ^ 2) +
        (∫ x in l..r, (deriv (U t) x / 2 - (θ / 2) *
          (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t, x) +
            physicalKSFootGeometry φ₀ hφ h hac (t, x) + (deriv (Δ t) x) ^ 2 / 2)) * Y x ^ 2) := by
  dsimp only
  filter_upwards [Measure.ae_ae_of_ae_prod
    (physicalKSHeightWeight_material_ae φ₀ hφ (θ := θ) hh ha hac)] with t hmat
  intro ht P hP l r hl hr hdl hdr
  have hs := physicalKSHeightWeight_spatial_conjugation φ₀ hφ (θ := θ) hh (ha.trans ht.1)
    P hP l r hl hr hdl hdr
  dsimp only at hs
  rw [hs]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hmat] with x hx _
  have hx' := hx ht
  rw [hx']

/-- Time differentiation of the local conjugated energy density needs only the actual
almost-everywhere time derivative of the height gap. -/
theorem physicalKSHeightWeight_ae_energy_density_time (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ a c : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c)
    (P : ℝ → ℝ → ℝ) (hP : ∀ t x : ℝ, DifferentiableAt ℝ (fun s => P s x) t) :
    let b := physicalKSHeightWeight φ₀ hφ h θ
    ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)), z.1 ∈ Ioo a c →
      let Y := fun s => Real.exp (-b s z.2) * P s z.2
      let Q := Real.exp (-b z.1 z.2) * Y z.1
      HasDerivAt (fun s => (Y s)^2 / 2)
        (Q * deriv (fun s => P s z.2) z.1 - deriv (fun s => b s z.2) z.1 * (Y z.1)^2) z.1 := by
  dsimp only
  filter_upwards [physicalKSHeightGap_ae_prod_time_differentiable φ₀ hφ hh ha hac] with z hz
  intro ht
  let b := fun t => physicalKSHeightWeight φ₀ hφ h θ t z.2
  let V := fun t => P t z.2
  have hb : DifferentiableAt ℝ b z.1 := ((hz ht).const_mul (θ / 2))
  have hd := derivative_exp_weight_mul (s := -1) hb.hasDerivAt (hP z.1 z.2).hasDerivAt
  simp only [neg_one_mul] at hd
  apply ((hd.pow 2).div_const 2).congr_deriv
  dsimp only [V, b]
  ring

end KS.Stability
