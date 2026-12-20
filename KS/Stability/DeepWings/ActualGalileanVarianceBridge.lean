import KS.Stability.DeepWings.ActualShortLayerConstruction
import KS.Stability.DeepWings.ActualWingSampleVarianceTransfer

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The measured physical wing variance consumed by the lab-frame
relative energy is exactly the same moving finite-layer integral.
The Galilean shift is computed at the same actual time. -/
theorem actual_deep_wing_physical_variance_eq_galilean
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch t c d m : ℝ)
    (ζ : ℝ→ℝ) :
    let o := p*(t-epoch)
    let U := physicalKSHeightSlope φ hφ t
    let V := physicalKSGalileanVelocity φ hφ p epoch t
    (∫ x in (c+o)..(d+o),ζ (x-o)*(U x-(m+p))^2)=
      (∫ x in c..d,ζ x*(V x-m)^2) := by
  intro o U V
  have H := intervalIntegral.integral_comp_add_right
    (f:=fun x=>ζ (x-o)*(U x-(m+p))^2) (a:=c) (b:=d) o
  rw [←H]
  apply intervalIntegral.integral_congr
  intro x _
  change ζ (x+o-o)*(U (x+o)-(m+p))^2=ζ x*(V x-m)^2
  rw [add_sub_cancel_right]
  change ζ x*(U (x+o)-(m+p))^2=ζ x*(U (x+o)-p-m)^2
  ring

end KS.Stability
