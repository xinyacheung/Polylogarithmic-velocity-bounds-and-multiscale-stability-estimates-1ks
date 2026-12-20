import KS.Stability.PhysicalSpace.ActualFiniteLayerSpatialSum
import KS.Stability.Clamped.LocalWeightForm

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The clamped spatial form for the actual finite-layer sum in the
current Galilean frame. The test is clamped only at the two real
ends of its integration interval. -/
theorem physicalFiniteObservedLayers_clamped_weak_form {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ t c d : ℝ)
    (ht : 0 < t) (hcd : c < d) (htI : ∀ i, t ∈ Icc (j i).a (j i).b)
    (hBuf : ∀ i x, x ∈ Icc c d →
      x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (P : ℝ → ℝ) (hP : ContDiff ℝ 4 P)
    (hc : P c = 0) (hd : P d = 0) (hc₁ : deriv P c = 0) (hd₁ : deriv P d = 0) :
    let B := fun x => ∑ i, (j i).observe p s₀ x t
    let Y := fun x => Real.exp (-B x)*P x
    let A := deriv B
    let Q := fun x => Real.exp (-B x)*Y x
    let U := physicalKSGalileanVelocity φ hφ p s₀ t
    let P₂ := deriv (deriv P)
    let P₄ := deriv (deriv P₂)
    ((∫ x in c..d,(-P₄ x-P₂ x)*Q x) =
      ∫ x in c..d,-((deriv (deriv Y) x+A x^2*Y x)^2)+
        (2*A x*deriv Y x+deriv A x*Y x)^2+deriv Y x^2-(A x*Y x)^2) ∧
    ((∫ x in c..d,(-U x*deriv P x)*Q x) =
      ∫ x in c..d,(deriv U x/2-U x*A x)*(Y x)^2) := by
  dsimp only
  obtain ⟨hB,_,K,hL⟩ := physicalFiniteObservedLayers_local_weight j p s₀ t c d ht htI hBuf
  let U := physicalKSGalileanVelocity φ hφ p s₀ t
  have hU₀ := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t ht).1
  have hd₃ : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ hφ t x)) := hU₀.deriv'
  have hS : ContDiff ℝ 1 (physicalKSHeightSlope φ hφ t) := by
    unfold physicalKSHeightSlope
    rw [iteratedDeriv_one]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hd₃.of_le (by norm_num)))
  have hU : ContDiff ℝ 1 U :=
    (hS.comp (contDiff_id.add contDiff_const)).sub contDiff_const
  exact weak_conjugation_local_spatial_and_transport hcd hB hL hP hU hc hd hc₁ hd₁


end KS.Stability
