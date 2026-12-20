import KS.Stability.DeepWings.ActualShapeReferenceForm
import KS.Stability.DeepWings.ActualRelativeFlux

open Set MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

private theorem actual_deep_wing_moving_residual_flux (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t c d : ℝ} (tp : 0<t)
    (χ S Bₐ : ℝ → ℝ) (m mₜ aₜ zₜ : ℝ)
    (χc : ContDiff ℝ 4 χ) (Sc : ContDiff ℝ 4 S) (Bac : Continuous Bₐ)
    (edges : ∀ x∈({c,d} : Set ℝ),∀ j<4,iteratedDeriv j χ x=0) :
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
        deriv χ x*(V x)^2*((S x-zₜ)/2+V x/3)-χ x*V x*(mₜ+aₜ*Bₐ x)+χ x*V x*(-iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x)) := by
  intro U V ζₜ Sₜ phase
  have cz : Continuous ζₜ := continuous_const.mul (χc.continuous_deriv (by norm_num))
  have cs : Continuous Sₜ := continuous_const.add (continuous_const.mul Bac)
  let F := fun x => -χ x*(iteratedDeriv 2 V x)^2+
        (χ x+2*iteratedDeriv 2 χ x)*(deriv V x)^2-
        (χ x*deriv S x+iteratedDeriv 4 χ x+iteratedDeriv 2 χ x)*(V x)^2/2+
        deriv χ x*(V x)^2*((S x-zₜ)/2+V x/3)-χ x*V x*(mₜ+aₜ*Bₐ x)+χ x*V x*(-iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x)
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
    have s2 := Sc.continuous_iteratedDeriv (m:=2) (by norm_num)
    have s4 := Sc.continuous_iteratedDeriv (m:=4) (by norm_num)
    dsimp only [F]
    fun_prop
  have Pc : Continuous P := (χc.continuous.mul Vc.continuous).mul (Sc.continuous_deriv (by norm_num))
  calc
    _ = ∫ x in c..d,F x+(-m)*P x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [F,P,ζₜ,Sₜ,U,V]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (Fc.intervalIntegrable c d) ((Pc.intervalIntegrable c d).const_mul _),
        intervalIntegral.integral_const_mul,show (∫ x in c..d,P x)=0 from phase,mul_zero,add_zero]

/-- On the true physical relative energy, consume the cutoff spectral
margin without assuming the reference is an exact KS wave. The reference
defect is retained in the same integral as the moving-shell flux. -/
theorem actual_deep_wing_shape_physical_residual_payment (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t c d : ℝ} (tp : 0<t) (_cd : c≤d)
    (ψ S Bₐ : ℝ → ℝ) (m mₜ aₜ zₜ κ rank : ℝ)
    (ψc : ContDiff ℝ 4 ψ) (Sc : ContDiff ℝ 4 S) (Bac : Continuous Bₐ)
    (ends : ∀ x∈({c,d} : Set ℝ),∀ j<4,iteratedDeriv j ψ x=0) :
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x => U x-S x
    let χ := ψ*ψ
    let F := ψ*V
    let cut := fun x => 6*(deriv ψ x)^2*(deriv V x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(V x)^2
    let shell := fun x => deriv χ x*(V x)^2*((S x-zₜ)/2+V x/3)-χ x*V x*(mₜ+aₜ*Bₐ x)+χ x*V x*(-iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x)
    let ζₜ := fun x => -zₜ*deriv χ x
    let Sₜ := fun x => mₜ+aₜ*Bₐ x
    (∫ x in c..d,χ x*V x*deriv S x)=0 →
    κ*(∫ x in c..d,(iteratedDeriv 2 F x)^2)≤
      (∫ x in c..d,(iteratedDeriv 2 F x)^2+deriv S x*(F x)^2/2)+rank →
      (∫ x in c..d,ζₜ x*(V x)^2/2+χ x*V x*
        (-iteratedDeriv 4 U x-iteratedDeriv 2 U x-U x*deriv U x-Sₜ x))+
        κ*(∫ x in c..d,(iteratedDeriv 2 F x)^2)≤
          rank+(∫ x in c..d,(deriv F x)^2+cut x+shell x) := by
  intro U V χ F cut shell ζₜ Sₜ phase spectral
  have χc : ContDiff ℝ 4 χ := ψc.mul ψc
  have χedge (x : ℝ) (hx : x∈({c,d} : Set ℝ)) (j : ℕ) (Hj : j<4) : iteratedDeriv j χ x=0 := by
    have H : ContDiff ℝ j ψ := ψc.of_le (by exact_mod_cast Hj.le)
    dsimp only [χ]
    rw [iteratedDeriv_mul H.contDiffAt H.contDiffAt]
    apply Finset.sum_eq_zero
    intro i hi
    have il : i≤j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [ends x hx i (il.trans_lt Hj)]
    ring
  have Vc : ContDiff ℝ 4 V := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).sub Sc
  have Fc : ContDiff ℝ 4 F := ψc.mul Vc
  let L : ℝ → ℝ := fun x => -χ x*(iteratedDeriv 2 V x)^2+
      (χ x+2*iteratedDeriv 2 χ x)*(deriv V x)^2-
      (χ x*deriv S x+iteratedDeriv 4 χ x+iteratedDeriv 2 χ x)*(V x)^2/2
  let P : ℝ → ℝ := fun x => (iteratedDeriv 2 F x)^2+deriv S x*(F x)^2/2
  let B : ℝ → ℝ := fun x => -P x+(deriv F x)^2+cut x
  have mov := actual_deep_wing_moving_residual_flux φ hφ tp χ S Bₐ m mₜ aₜ zₜ χc Sc Bac χedge phase
  have shape := actual_deep_wing_shape_reference_form ψ V S ψc
    (Vc.of_le (by norm_num)) (Sc.of_le (by norm_num)) c d ends
  have ref : (∫ x in c..d,L x)=(∫ x in c..d,B x) := by
    refine shape.trans ?_
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [B,P,cut,F]
    ring
  have c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) : Continuous (iteratedDeriv 2 f) :=
    hf.continuous_iteratedDeriv (m:=2) (by norm_num)
  have χ2 := c2 χc
  have χ4 := χc.continuous_iteratedDeriv (m:=4) (by norm_num)
  have V1 := Vc.continuous_deriv (by norm_num)
  have V2 := c2 Vc
  have F1 := Fc.continuous_deriv (by norm_num)
  have F2 := c2 Fc
  have ψ1 := ψc.continuous_deriv (by norm_num)
  have ψ2 := c2 ψc
  have ψ3 := ψc.continuous_iteratedDeriv (m:=3) (by norm_num)
  have χ1 := χc.continuous_deriv (by norm_num)
  have S1 := Sc.continuous_deriv (by norm_num)
  have Lc : Continuous L := by dsimp only [L]; fun_prop
  have S2 := c2 Sc
  have S4 := Sc.continuous_iteratedDeriv (m:=4) (by norm_num)
  have Sc' : Continuous shell := by dsimp only [shell]; fun_prop
  have Pc : Continuous P := by dsimp only [P]; fun_prop
  have cutc : Continuous cut := by dsimp only [cut]; fun_prop
  have Tcap : Continuous (fun x => (deriv F x)^2+cut x+shell x) :=
    ((F1.pow 2).add cutc).add Sc'
  have Bc : Continuous B := (Pc.neg.add (F1.pow 2)).add cutc
  have equal :
      (∫ x in c..d,ζₜ x*(V x)^2/2+χ x*V x*
        (-iteratedDeriv 4 U x-iteratedDeriv 2 U x-U x*deriv U x-Sₜ x)) =
      (∫ x in c..d,((deriv F x)^2+cut x+shell x)-P x) := by
    refine mov.trans ?_
    calc
      _ = ∫ x in c..d,L x+shell x := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only [L,shell,ζₜ,V,U]
        ring
      _ = ∫ x in c..d,B x+shell x := by
        rw [intervalIntegral.integral_add (Lc.intervalIntegrable c d) (Sc'.intervalIntegrable c d),
          intervalIntegral.integral_add (Bc.intervalIntegrable c d) (Sc'.intervalIntegrable c d),ref]
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only [B]
        ring
  rw [equal,intervalIntegral.integral_sub (Tcap.intervalIntegrable c d) (Pc.intervalIntegrable c d)]
  change κ*(∫ x in c..d,(iteratedDeriv 2 F x)^2)≤(∫ x in c..d,P x)+rank at spectral
  linarith only [spectral]

end KS.Stability
