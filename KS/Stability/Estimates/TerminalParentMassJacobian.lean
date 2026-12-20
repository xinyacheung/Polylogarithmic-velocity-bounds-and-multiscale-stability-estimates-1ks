import KS.Stability.PhysicalSpace.ActualTerminalParentThreshold
import KS.Stability.Localization.HyperbolicActualField
import KS.Stability.Localization.HyperbolicJacobian
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Terminal square mass is exactly invariant under the actual hyperbolic
rescaling, at the same physical time and spatial center. -/
theorem actual_terminal_parent_mass_jacobian (C l : ℝ)
    (z : LocalParentSample) (hP : z.Protect C) (hB : 0<z.radius) :
    let w := finiteProtectedHLSlowVelocity z.φ z.realφ z.p z.epoch z.center
      (z.ρ*z.radius^(1/6:ℝ)) (z.radius^(5/6:ℝ))
    (∫ y in -l..l,(w 0 y)^2)=z.terminalMass l := by
  intro w
  have P : 0<z.epoch := by
    obtain ⟨_,_,past,_,_⟩ := hP
    have H := past 0
      ⟨neg_nonpos.mpr (Real.rpow_nonneg hB.le _),le_rfl⟩
    simpa only [mul_zero,add_zero] using H
  obtain ⟨field,jet⟩ := local_hyperbolic_field z.φ z.realφ (p:=z.p)
    (epoch:=z.epoch) (x₀:=z.center) (ρ:=z.ρ) hB
  have J := (local_hyperbolic_jacobians z.velocity w (a:=0) (b:=0) (l:=-l) (h:=l) hB field
    (fun t ht x => by
      have eq : t=0 := le_antisymm ht.2 ht.1
      have past : 0<z.epoch+z.ρ^4*(z.radius^(3/2:ℝ)*t) := by
        simpa only [eq,mul_zero,add_zero] using P
      exact jet t past x)).1 0
  simpa only [mul_zero,mul_neg,mul_comm z.radius l,LocalParentSample.terminalMass] using J

end KS.Stability
