import KS.Stability.DeepWings.ActualShapeResidualPayment
import KS.Stability.DeepWings.ActualFrozenPhaseLipschitz
open Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- At the true sampled minimum, apply the reference-wave certificate
to the instantaneous relative curvature, retaining the true reference defect. The time derivative of
the minimizing phase is never part of the proof. -/
theorem actual_deep_wing_minimized_residual_payment {ι : Type*} (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {a b c d t : ℝ} (ap : 0<a)
    (cd : c≤d) (ht : t∈Ioo a b)
    (ψ : ℝ → ℝ) (ψc : ContDiff ℝ 4 ψ)
    (ζ : ℝ → ℝ → ℝ) (ζfix : ζ t=ψ*ψ)
    (S : ι → ℝ → ℝ → ℝ) (i : ι) (Sc : ContDiff ℝ 4 (S i t))
    (Bₐ : ℝ → ℝ) (Bac : Continuous Bₐ) (m mₜ aₜ zₜ κ rank : ℝ) (K : ℝ≥0)
    (ends : ∀ x∈({c,d} : Set ℝ),∀ j<4,iteratedDeriv j ψ x=0)

    (dz : ∀ x∈Icc c d,HasDerivAt (fun s => ζ s x) (-zₜ*deriv (ψ*ψ) x) t)
    (ds : ∀ x∈Icc c d,HasDerivAt (fun s => S i s x) (mₜ+aₜ*Bₐ x) t) :
    let U := physicalKSHeightSlope φ hφ
    let V := fun x => U t x-S i t x
    let W := ψ*V
    let F := fun τ x => ζ τ x*(U τ x-S i τ x)^2/2
    let G := fun x => (-zₜ*deriv (ψ*ψ) x)*(V x)^2/2+ζ t x*V x*
      (-iteratedDeriv 4 (U t) x-iteratedDeriv 2 (U t) x-U t x*deriv (U t) x-(mₜ+aₜ*Bₐ x))
    let E := fun τ => sInf (range (fun q => ∫ x in c..d,ζ τ x*(U τ x-S q τ x)^2/2))
    let cut := fun x => 6*(deriv ψ x)^2*(deriv V x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(V x)^2
    let shell := fun x => deriv (ψ*ψ) x*(V x)^2*((S i t x-zₜ)/2+V x/3)-(ψ*ψ) x*V x*(mₜ+aₜ*Bₐ x)
      +(ψ*ψ) x*V x*(-iteratedDeriv 4 (S i t) x-iteratedDeriv 2 (S i t) x-(S i t x-m)*deriv (S i t) x)
    ContinuousOn (Function.uncurry F) (Ioo a b ×ˢ Icc c d) →
    ContinuousOn G (Icc c d) →
    (∀ x∈Icc c d,LipschitzOnWith K (fun τ => F τ x) (Ioo a b)) →
    (∀ τ∈Ioo a b,BddBelow (range (fun q => ∫ x in c..d,ζ τ x*(U τ x-S q τ x)^2/2))) →
    E t=(∫ x in c..d,F t x) →
    (∫ x in c..d,(ψ*ψ) x*V x*deriv (S i t) x)=0 →
    κ*(∫ x in c..d,(iteratedDeriv 2 W x)^2)≤
      (∫ x in c..d,(iteratedDeriv 2 W x)^2+deriv (S i t) x*(W x)^2/2)+rank →
    ∀ D,HasDerivAt E D t →
    D+κ*(∫ x in c..d,(iteratedDeriv 2 W x)^2)≤
      rank+(∫ x in c..d,(deriv W x)^2+cut x+shell x) := by
  intro U V W F G E cut shell cF cG lip below touch phase spectral D dE
  have H := actual_deep_wing_frozen_phase_time_lip φ hφ ap cd ht ζ
    (fun _ x => -zₜ*deriv (ψ*ψ) x) S (fun _ _ x => mₜ+aₜ*Bₐ x)
    i K dz ds cF cG lip below touch D dE
  have P := actual_deep_wing_shape_physical_residual_payment φ hφ (ap.trans ht.1) cd ψ (S i t) Bₐ m mₜ aₜ zₜ κ rank
    ψc Sc Bac ends phase spectral
  rw [H]
  change (∫ x in c..d,G x)+κ*(∫ x in c..d,(iteratedDeriv 2 W x)^2)≤_
  simpa only [G,ζfix] using P

end KS.Stability
