import KS.Stability.DeepWings.ActualFixedPureTemplate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Filter MeasureTheory SchwartzMap
open scoped Topology
namespace KS.Stability

/-- Differentiate the actual frozen phase using its measured
amplitude, without differentiating a shooting root or the
selected phase. The amplitude identity is used on the same
positive time neighborhood. -/
theorem actual_deep_wing_frozen_phase_amplitude_time_jet
    (Φ m a : ℝ→ℝ) {t m₁ a₁ ξ x : ℝ}
    (dm : HasDerivAt m m₁ t) (da : HasDerivAt a a₁ t) (ap : 0<a t)
    (df : DifferentiableAt ℝ Φ ((a t)^(1/3:ℝ)*(x-ξ))) :
    let k := fun s=> (a s)^(1/3:ℝ)
    let y := k t*(x-ξ)
    HasDerivAt (fun s=>m s+a s*Φ (k s*(x-ξ)))
      (m₁+a₁*(Φ y+y*deriv Φ y/3)) t := by
  intro k y
  let k₁ := a₁*(1/3:ℝ)*(a t)^(1/3-1:ℝ)
  have dk : HasDerivAt k k₁ t := by
    exact da.rpow_const (p:=(1/3:ℝ)) (Or.inl ap.ne')
  have near : ∀ᶠ s in 𝓝 t,0<a s :=
    da.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ap)
  have same : (fun s=>(k s)^3)=ᶠ[𝓝 t] a := near.mono fun s hs=>by
    change ((a s)^(1/3:ℝ))^3=a s
    rw [←Real.rpow_natCast,←Real.rpow_mul hs.le]
    norm_num
  have h : 3*(k t)^2*k₁=a₁ := by
    simpa using (dk.fun_pow 3).unique (da.congr_of_eventuallyEq same)
  have P := actual_deep_wing_fixed_template_time_jet Φ m k (ξ:=ξ) (x:=x) dm dk df
  have P' := P.congr_of_eventuallyEq
    (same.mono fun s hs=>by
      change k s ^ 3 = a s at hs
      change m s+a s*Φ (k s*(x-ξ))=m s+k s^3*Φ (k s*(x-ξ))
      rw [hs])
  rw [h] at P'
  exact P'


end KS.Stability
