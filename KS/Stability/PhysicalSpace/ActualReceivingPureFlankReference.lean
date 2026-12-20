import KS.Stability.PhysicalSpace.ActualReceivingPureFlankFullCell
import KS.Stability.PhysicalSpace.FlankActualPureComparison

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The actual pure weak cell integral differs from its frozen
reference by exactly the signed coefficient residual. Both endpoint
fluxes belong to the full receiving cell. -/
theorem actual_receiving_pure_flank_reference_defect
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : 0<r) {K r₀ r₁ : ℝ} (hK : 0<K)
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20)
    {t : ℝ} (ht : 0<t) (l u : ℝ) (hlu : l≤u)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    (hFA : AbsolutelyContinuousOnInterval F l u)
    (hDA : AbsolutelyContinuousOnInterval (deriv F) l u)
    (hl : F l=0) (hu : F u=0) (hdl : deriv F l=0) (hdu : deriv F u=0) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let U := physicalKSHeightSlope φ hφ t
    let wₜ := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let m := fun x => deriv U x/2+
      (deriv (fun s => Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x)) t+
        U x*deriv (fun y => Real.log (w y)) x)/2
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wₜ x
    let G := fun x => -(deriv (deriv F) x)*(w x*deriv (deriv F) x+
      2*deriv w x*deriv F x+deriv (deriv w) x*F x)+
      deriv F x*(w x*deriv F x+deriv w x*F x)-U x*w x*F x*deriv F x+
      wₜ x*(F x)^2/2
    let R := fun x => 2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+
      (w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    IntervalIntegrable G volume l u →
      (∫ x in l..u,linearizedHeightWeakJetDensity (b x) (a x) (deriv a x) (m x)
        (F x) (deriv F x) (deriv (deriv F) x))-(∫ x in l..u,Ref x) =
        ∫ x in l..u,R x := by
  intro w U wt b a m C V G R Ref hG
  have E := actual_receiving_pure_flank_full_cell φ hφ r hr hK h₀ h₁ hPos ht
    l u F hF hl hu hG
  have hD := physicalFlank_reference_cell_exact_defect φ hφ r hr hK r₀ r₁ ht
    l u hlu F (hF.differentiable (by decide)) hFA hDA hl hu hdl hdu
  have hVel : (physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t).velocity=U := rfl
  have hJ : IntervalIntegrable (fun x => G x-Ref x) volume l u := by
    simpa only [G,Ref,R,V,w,wt,C,hVel,iteratedDeriv_succ,iteratedDeriv_zero] using hD.1
  have hR : (∫ x in l..u,G x-Ref x)=∫ x in l..u,R x := by
    simpa only [G,Ref,R,V,w,wt,C,hVel,iteratedDeriv_succ,iteratedDeriv_zero] using hD.2
  have hRef : IntervalIntegrable Ref volume l u := by
    have H := hG.sub hJ
    have e : (fun x => G x-(G x-Ref x))=Ref := funext (fun x => sub_sub_cancel _ _)
    rwa [e] at H
  change (∫ x in l..u,linearizedHeightWeakJetDensity (b x) (a x) (deriv a x) (m x)
      (F x) (deriv F x) (deriv (deriv F) x))=∫ x in l..u,G x at E
  rw [E,←intervalIntegral.integral_sub hG hRef,hR]


end KS.Stability
