import KS.Stability.DeepWings.ActualRelativeFlux
open Set MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Relative flux in the physical coordinate of an isolated marker.
The transport shell depends on the velocity relative to the marker.
The instantaneous midpoint drift of the reference wave cancels by the
actual phase orthogonality. Both parameter derivatives remain. -/
theorem actual_deep_wing_moving_relative_flux (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t c d : ℝ} (tp : 0<t) (cd : c≤d)
    (χ S Bₐ : ℝ → ℝ) (m mₜ aₜ zₜ : ℝ)
    (χc : ContDiff ℝ 4 χ) (Sc : ContDiff ℝ 4 S) (Bac : Continuous Bₐ)
    (edges : ∀ x∈({c,d} : Set ℝ),∀ j<4,iteratedDeriv j χ x=0)
    (profile : ∀ x∈Icc c d,-iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x=0) :
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x => U x-S x
    let ζₜ := fun x => -zₜ*deriv χ x
    let Sₜ := fun x => mₜ+aₜ*Bₐ x
    (∫ x in c..d,χ x*V x*deriv S x)=0 →
      (∫ x in c..d,ζₜ x*(V x)^2/2+χ x*V x*
        (-iteratedDeriv 4 U x-iteratedDeriv 2 U x-U x*deriv U x-Sₜ x)) =
      (∫ x in c..d,-χ x*(iteratedDeriv 2 V x)^2+
        (χ x+2*iteratedDeriv 2 χ x)*(deriv V x)^2-
        (χ x*deriv S x+iteratedDeriv 4 χ x+iteratedDeriv 2 χ x)*(V x)^2/2+
        deriv χ x*(V x)^2*((S x-zₜ)/2+V x/3)-χ x*V x*(mₜ+aₜ*Bₐ x)) := by
  intro U V ζₜ Sₜ phase
  have cz : Continuous ζₜ := continuous_const.mul (χc.continuous_deriv (by norm_num))
  have cs : Continuous Sₜ := continuous_const.add (continuous_const.mul Bac)
  let F := fun x => -χ x*(iteratedDeriv 2 V x)^2+
        (χ x+2*iteratedDeriv 2 χ x)*(deriv V x)^2-
        (χ x*deriv S x+iteratedDeriv 4 χ x+iteratedDeriv 2 χ x)*(V x)^2/2+
        deriv χ x*(V x)^2*((S x-zₜ)/2+V x/3)-χ x*V x*(mₜ+aₜ*Bₐ x)
  let P := fun x => χ x*V x*deriv S x
  have bal := actual_deep_wing_relative_flux φ hφ tp χ ζₜ S Sₜ χc Sc cz cs edges
  refine bal.trans ?_
  have Vc : ContDiff ℝ 4 V := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).sub Sc
  have Fc : Continuous F := by
    have c0 := χc.continuous
    have c1 := χc.continuous_deriv (by norm_num)
    have c2 := χc.continuous_iteratedDeriv (m:=2) (by norm_num)
    have c4 := χc.continuous_iteratedDeriv (m:=4) (by norm_num)
    have vp := Vc.continuous_deriv (by norm_num)
    have vpp := Vc.continuous_iteratedDeriv (m:=2) (by norm_num)
    have sc := Sc.continuous
    have sd := Sc.continuous_deriv (by norm_num)
    dsimp only [F]
    fun_prop
  have Pc : Continuous P := (χc.continuous.mul Vc.continuous).mul (Sc.continuous_deriv (by norm_num))
  calc
    _ = ∫ x in c..d,F x+(-m)*P x := by
      apply intervalIntegral.integral_congr
      intro x hx
      have sc := profile x (by simpa only [uIcc_of_le cd] using hx)
      dsimp only [F,P,ζₜ,Sₜ,U,V] at *
      linear_combination (χ x*(physicalKSHeightSlope φ hφ t x-S x))*sc
    _ = _ := by
      rw [intervalIntegral.integral_add (Fc.intervalIntegrable c d) ((Pc.intervalIntegrable c d).const_mul _),
        intervalIntegral.integral_const_mul,show (∫ x in c..d,P x)=0 from phase,mul_zero,add_zero]

end KS.Stability
