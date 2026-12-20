import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
namespace KS.Stability
/-- Centering the entropy at any contact gradient only consumes the
already proved Burgers conservation and the constant-test derivative.
The resulting current has the same direction of entropy inequality. -/
theorem local_centered_entropy_current {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (u tx xx : Z → ℝ) (p : ℝ)
    (it : Integrable tx μ) (ix : Integrable xx μ)
    (im : Integrable (fun z => tx z*u z+xx z*(u z)^2/2) μ)
    (ie : Integrable (fun z => tx z*(u z)^2/2+xx z*(u z)^3/3) μ)
    (zt : (∫ z,tx z ∂μ)=0) (zx : (∫ z,xx z ∂μ)=0)
    (mass : (∫ z,tx z*u z+xx z*(u z)^2/2 ∂μ)=0)
    (entropy : 0≤∫ z,tx z*(u z)^2/2+xx z*(u z)^3/3 ∂μ) :
    0≤∫ z,((u z-p)^2/2)*(tx z+p*xx z)+((u z-p)^3/3)*xx z ∂μ := by
  let m := fun z => tx z*u z+xx z*(u z)^2/2
  let e := fun z => tx z*(u z)^2/2+xx z*(u z)^3/3
  have eqn : (fun z => ((u z-p)^2/2)*(tx z+p*xx z)+((u z-p)^3/3)*xx z)=
      (fun z => e z-p*m z+(p^2/2)*tx z+(p^3/6)*xx z) := by
    funext z; dsimp only [m,e]; ring
  have em : Integrable (fun z => e z-p*m z) μ := ie.sub (im.const_mul p)
  have et : Integrable (fun z => e z-p*m z+(p^2/2)*tx z) μ := em.add (it.const_mul _)
  have E : Integrable e μ := ie
  have PM : Integrable (fun z => p*m z) μ := im.const_mul _
  rw [eqn,integral_add et (ix.const_mul (p^3/6)),integral_add em (it.const_mul (p^2/2)),integral_sub E PM]
  simp only [integral_const_mul,zt,zx,show (∫ z,m z ∂μ)=0 from mass,mul_zero,add_zero,sub_zero]
  exact entropy
/-- Differentiating a Gibbs weight in the constant-speed frame uses
the same two physical derivatives of the Hamilton-Jacobi potential. -/
theorem local_centered_gibbs_slots (ut ux v p : ℝ) :
    (ut+(v+p)^2/2)+p*(ux-(v+p))=ut+p*ux-p^2/2+v^2/2 ∧
    ux-(v+p)=(ux-p)-v := by constructor <;> ring


end KS.Stability
