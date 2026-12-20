import KS.Stability.Clamped.LocalWeightExtension

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- The clamped spatial form only needs the true observation weight
and its first Lipschitz derivative on the test interval. The extension
is discarded in the identity, including in the a.e. curvature term. -/
theorem weak_conjugation_local_spatial_and_transport {b P U : ℝ → ℝ} {a c : ℝ} {K : NNReal}
    (hac : a < c)
    (hb : ∀ x ∈ Icc a c, DifferentiableAt ℝ b x)
    (hA : LipschitzOnWith K (deriv b) (Icc a c))
    (hP : ContDiff ℝ 4 P) (hU : ContDiff ℝ 1 U)
    (ha : P a = 0) (hc : P c = 0) (hda : deriv P a = 0) (hdc : deriv P c = 0) :
    let Y := fun x => Real.exp (-b x)*P x
    let A := deriv b
    let Q := fun x => Real.exp (-b x)*Y x
    let P₂ := deriv (deriv P)
    let P₄ := deriv (deriv P₂)
    ((∫ x in a..c,(-P₄ x-P₂ x)*Q x) =
      ∫ x in a..c,-((deriv (deriv Y) x+A x^2*Y x)^2)+
        (2*A x*deriv Y x+deriv A x*Y x)^2+deriv Y x^2-(A x*Y x)^2) ∧
    ((∫ x in a..c,(-U x*deriv P x)*Q x) =
      ∫ x in a..c,(deriv U x/2-U x*A x)*(Y x)^2) := by
  dsimp only
  let Y := fun x => Real.exp (-b x)*P x
  let A := deriv b
  let Q := fun x => Real.exp (-b x)*Y x
  let P₂ := deriv (deriv P)
  let P₄ := deriv (deriv P₂)
  obtain ⟨B,hB,hBD,hBA,hBAL⟩ := affine_extension_of_local_spatial_weight hac
    (fun x hx => (hb x hx).hasDerivAt) hA
  let Z := fun x => Real.exp (-B x)*P x
  let Z₀ := fun x => Real.exp (-B x)*Z x
  have hZ (x : ℝ) (hx : x ∈ Icc a c) : Z x=Y x := by dsimp only [Z,Y]; rw [hB hx]
  have hZ₀ (x : ℝ) (hx : x ∈ Icc a c) : Z₀ x=Q x := by dsimp only [Z₀,Q]; rw [hB hx,hZ x hx]
  have hD (x : ℝ) (hx : x ∈ Ioo a c) :
      deriv Z x=deriv Y x ∧ deriv (deriv Z) x=deriv (deriv Y) x ∧ deriv (deriv B) x=deriv A x := by
    have H (y : ℝ) (hy : y ∈ Ioo a c) : deriv Z y=deriv Y y := by
      have hN : ∀ᶠ u in 𝓝 y, u ∈ Ioo a c := Ioo_mem_nhds hy.1 hy.2
      have E : Z =ᶠ[𝓝 y] Y := hN.mono fun u hu => hZ u ⟨hu.1.le,hu.2.le⟩
      exact E.deriv_eq
    have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo a c := Ioo_mem_nhds hx.1 hx.2
    have E₁ : deriv Z =ᶠ[𝓝 x] deriv Y := hN.mono fun y hy => H y hy
    have E₂ : deriv B =ᶠ[𝓝 x] A := hN.mono fun _ hy => hBA ⟨hy.1.le,hy.2.le⟩
    exact ⟨H x hx,E₁.deriv_eq,E₂.deriv_eq⟩
  have hc₀ : ∀ᵐ x : ℝ, x ≠ c := by
    apply ae_iff.mpr
    classical
    simpa only [not_not,ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) c
  have E := weak_conjugation_spatial_integral hBD hBAL hP a c ha hc hda hdc
  have E₀ := weak_conjugation_transport_integral hBD hBAL (hP.of_le (by norm_num)) hU a c ha hc
  change (∫ x in a..c,(-P₄ x-P₂ x)*Z₀ x) =
    ∫ x in a..c,-((deriv (deriv Z) x+(deriv B x)^2*Z x)^2)+
      (2*deriv B x*deriv Z x+deriv (deriv B) x*Z x)^2+deriv Z x^2-(deriv B x*Z x)^2 at E
  change (∫ x in a..c,(-U x*deriv P x)*Z₀ x) =
    ∫ x in a..c,(deriv U x/2-U x*deriv B x)*(Z x)^2 at E₀
  constructor
  · calc
      _ = ∫ x in a..c,(-P₄ x-P₂ x)*Z₀ x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hac.le] at hx
        change (-P₄ x-P₂ x)*Q x = (-P₄ x-P₂ x)*Z₀ x
        rw [hZ₀ x hx]
      _ = _ := E
      _ = _ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hc₀] with x hn hx
        rw [uIoc_of_le hac.le] at hx
        obtain ⟨h₁,h₂,h₃⟩ := hD x ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩
        rw [h₁,h₂,h₃,hBA ⟨hx.1.le,hx.2⟩,hZ x ⟨hx.1.le,hx.2⟩]
  · calc
      _ = ∫ x in a..c,(-U x*deriv P x)*Z₀ x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hac.le] at hx
        change (-U x*deriv P x)*Q x = (-U x*deriv P x)*Z₀ x
        rw [hZ₀ x hx]
      _ = _ := E₀
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hac.le] at hx
        dsimp only
        rw [hBA hx,hZ x hx]


end KS.Stability
