import KS.Stability.DeepWings.ActualSpatialCost
import KS.Stability.PhysicalSpace.GalileanFrame
open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- The actual linear forcing on a moving wing is paid by the relative
velocity in that Galilean frame. The constant laboratory velocity
cancels by the zero cutoff traces and never enters the bound. -/
theorem actual_deep_wing_galilean_linear_flux (φ : H1)
    (realφ : star (h1ToL2 φ)=h1ToL2 φ) {t c d m s : ℝ} (tp : 0<t) (cd : c≤d)
    (ζ : ℝ → ℝ) (Z : ContDiff ℝ 3 ζ)
    (ends : ∀ x∈({c,d} : Set ℝ),ζ x=0 ∧ deriv ζ x=0 ∧ deriv (deriv ζ) x=0) :
    (∫ x in c..d,ζ x*physicalKSHeightLinearTerm φ realφ t (x+m*(t-s)))=
      ∫ x in c..d,(deriv ζ x+deriv (deriv (deriv ζ)) x)*physicalKSGalileanVelocity φ realφ m s t x := by
  let k := m*(t-s)
  let χ := fun x => ζ (x+(-k))
  have C : ContDiff ℝ 3 χ := Z.comp (by fun_prop)
  have D₁ : deriv χ=fun x => deriv ζ (x+(-k)) := by
    funext x
    exact deriv_comp_add_const ζ (-k) x
  have D₂ : deriv (deriv χ)=fun x => deriv (deriv ζ) (x+(-k)) := by
    rw [D₁]
    funext x
    exact deriv_comp_add_const (deriv ζ) (-k) x
  have D₃ : deriv (deriv (deriv χ))=fun x => deriv (deriv (deriv ζ)) (x+(-k)) := by
    rw [D₂]
    funext x
    exact deriv_comp_add_const (deriv (deriv ζ)) (-k) x
  have edge (x : ℝ) (hx : x∈({c+k,d+k} : Set ℝ)) :
      χ x=0 ∧ deriv χ x=0 ∧ deriv (deriv χ) x=0 := by
    have H : x+(-k) ∈ ({c,d} : Set ℝ) := by
      rcases Set.mem_insert_iff.mp hx with hx|hx
      · rw [hx,add_neg_cancel_right]
        simp
      · have hx' : x=d+k := hx
        rw [hx',add_neg_cancel_right]
        simp
    rw [D₂,D₁]
    exact ends _ H
  have E := actual_deep_wing_linear_flux φ realφ tp (show c+k≤d+k from add_le_add cd le_rfl) χ C edge
  let f := fun x => χ x*physicalKSHeightLinearTerm φ realφ t x
  let g := fun x => (deriv χ x+deriv (deriv (deriv χ)) x)*physicalKSHeightSlope φ realφ t x
  change (∫ x in c+k..d+k,f x)=∫ x in c+k..d+k,g x at E
  rw [←intervalIntegral.integral_comp_add_right f k,←intervalIntegral.integral_comp_add_right g k] at E
  have sub (x : ℝ) : x+m*(t-s)=x+k := rfl
  have h₁ (x : ℝ) : f (x+k)=ζ x*physicalKSHeightLinearTerm φ realφ t (x+m*(t-s)) := by
    dsimp only [f,χ,sub]
    rw [add_neg_cancel_right]
  have h₂ (x : ℝ) : g (x+k)=
      (deriv ζ x+deriv (deriv (deriv ζ)) x)*(physicalKSGalileanVelocity φ realφ m s t x+m) := by
    dsimp only [g]
    rw [D₃,D₁]
    dsimp only
    rw [add_neg_cancel_right]
    simp only [physicalKSGalileanVelocity,sub_add_cancel,sub]
  simp only [h₁,h₂] at E
  let q := fun x => deriv ζ x+deriv (deriv (deriv ζ)) x
  let U := physicalKSGalileanVelocity φ realφ m s t
  have qC : Continuous q := ((show ContDiff ℝ 2 (deriv ζ) from Z.deriv').continuous).add
    (show ContDiff ℝ 0 (deriv (deriv (deriv ζ))) from Z.deriv'.deriv'.deriv').continuous
  have quC : Continuous U := ((physicalKSHeightSlope_space_contDiff_four φ realφ tp).continuous.comp
    (continuous_id.add continuous_const)).sub continuous_const
  have zero : (∫ x in c..d,q x)=0 := by
    have der (x : ℝ) : HasDerivAt (fun y => ζ y+deriv (deriv ζ) y) (q x) x :=
      ((Z.differentiable (by norm_num) x).hasDerivAt).fun_add
        (((show ContDiff ℝ 1 (deriv (deriv ζ)) from Z.deriv'.deriv').differentiable (by norm_num) x).hasDerivAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (qC.intervalIntegrable c d)]
    simp only [(ends c (by simp)).1,(ends d (by simp)).1,(ends c (by simp)).2.2,(ends d (by simp)).2.2,zero_add,sub_self]
  change (∫ x in c..d,ζ x*physicalKSHeightLinearTerm φ realφ t (x+m*(t-s)))=
    ∫ x in c..d,q x*U x
  change (∫ x in c..d,ζ x*physicalKSHeightLinearTerm φ realφ t (x+m*(t-s)))=
    ∫ x in c..d,q x*(U x+m) at E
  simp_rw [mul_add,mul_comm _ m] at E
  have I : IntervalIntegrable (fun x => q x*U x) volume c d := (qC.mul quC).intervalIntegrable c d
  rw [intervalIntegral.integral_add I ((qC.intervalIntegrable c d).const_mul m),
    intervalIntegral.integral_const_mul,zero,mul_zero,add_zero] at E
  exact E

end KS.Stability
