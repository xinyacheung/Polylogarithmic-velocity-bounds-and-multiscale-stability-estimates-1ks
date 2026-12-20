import KS.Stability.DeepWings.ActualSupportedForm
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Exact cutoff relative-energy density at a true time of the
background KS solution. The template defect and the cubic wing term
are kept with their actual signs. -/
theorem actual_deep_wing_relative_flux (φ : H1)
    (realφ : star (h1ToL2 φ)=h1ToL2 φ) {t l r : ℝ} (tp : 0<t)
    (χ χt S St : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) (hS : ContDiff ℝ 4 S)
    (hχt : Continuous χt) (hSt : Continuous St)
    (edges : ∀ x∈({l,r} : Set ℝ),∀ j<4,iteratedDeriv j χ x=0) :
    let U := physicalKSHeightSlope φ realφ t
    let V := fun x => U x-S x
    let F := fun x => χt x*(V x)^2/2+χ x*V x*
      (-iteratedDeriv 4 U x-iteratedDeriv 2 U x-U x*deriv U x-St x)
    let R := fun x => -iteratedDeriv 4 S x-iteratedDeriv 2 S x-S x*deriv S x-St x
    (∫ x in l..r,F x) =
      ∫ x in l..r,-χ x*(iteratedDeriv 2 V x)^2+
        (χ x+2*iteratedDeriv 2 χ x)*(deriv V x)^2+
        (χt x+deriv χ x*S x-χ x*deriv S x-iteratedDeriv 4 χ x-iteratedDeriv 2 χ x)*(V x)^2/2+
        deriv χ x*(V x)^3/3+χ x*V x*R x := by
  intro U V F R
  have UC : ContDiff ℝ 4 U := physicalKSHeightSlope_space_contDiff_four φ realφ tp
  have VC : ContDiff ℝ 4 V := UC.sub hS
  have U1 : ContDiff ℝ 1 U := UC.of_le (by norm_num)
  let A := fun x => χ x*V x*(-iteratedDeriv 4 V x-iteratedDeriv 2 V x-U x*deriv V x)
  let B := fun x => -χ x*(iteratedDeriv 2 V x)^2+(χ x+2*iteratedDeriv 2 χ x)*(deriv V x)^2+
      (deriv (χ*U) x-iteratedDeriv 4 χ x-iteratedDeriv 2 χ x)*(V x)^2/2
  let T := fun x => χt x*(V x)^2/2-χ x*(V x)^2*deriv S x+χ x*V x*R x
  let H := fun x => -χ x*(iteratedDeriv 2 V x)^2+
        (χ x+2*iteratedDeriv 2 χ x)*(deriv V x)^2+
        (χt x+deriv χ x*S x-χ x*deriv S x-iteratedDeriv 4 χ x-iteratedDeriv 2 χ x)*(V x)^2/2+
        deriv χ x*(V x)^3/3+χ x*V x*R x
  let J := fun x => χ x*(V x)^3/6
  let J₁ := fun x => deriv χ x*(V x)^3/6+χ x*(V x)^2*deriv V x/2
  have jets (n : ℕ) (hn : n≤4) (x : ℝ) :
      iteratedDeriv n V x=iteratedDeriv n U x-iteratedDeriv n S x := by
    exact iteratedDeriv_fun_sub
      (UC.contDiffAt.of_le (by exact_mod_cast hn)) (hS.contDiffAt.of_le (by exact_mod_cast hn))
  have jd (x : ℝ) : HasDerivAt J (J₁ x) x := by
    have hu := (VC.differentiable (by norm_num) x).hasDerivAt
    have hw := (hχ.differentiable (by norm_num) x).hasDerivAt
    convert ((hw.fun_mul (hu.fun_pow 3)).div_const 6) using 1
    dsimp only [J₁]
    norm_num
    ring
  have vel (x : ℝ) : deriv U x=deriv V x+deriv S x := by
    have j := jets 1 (by decide) x
    simp only [iteratedDeriv_one] at j
    linarith
  have prod (x : ℝ) : deriv (χ*U) x=deriv χ x*U x+χ x*deriv U x :=
    (((hχ.differentiable (by decide) x).hasDerivAt).mul ((UC.differentiable (by decide) x).hasDerivAt)).deriv
  have f_eq (x : ℝ) : F x=A x+T x := by
    dsimp only [F,A,T,R]
    rw [jets 4 (by decide),jets 2 (by decide),vel]
    have v (x : ℝ) : U x=V x+S x := by dsimp only [V]; ring
    linear_combination -(χ x*V x*deriv S x)*(v x)
  have hj_eq (x : ℝ) : B x+T x=H x+J₁ x := by
    dsimp only [B,T,H,J₁]
    rw [prod,vel]
    have v : U x=V x+S x := by dsimp only [V]; ring
    rw [v]
    ring
  have smoothC {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (j : ℕ) (hj : j≤4) :
      Continuous (iteratedDeriv j f) := hf.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have cV₁ := VC.continuous_deriv (by norm_num)
  have cχ₁ := hχ.continuous_deriv (by norm_num)
  have cS₁ := hS.continuous_deriv (by norm_num)
  have cr : Continuous R :=
    (((smoothC hS 4 (by decide)).neg.sub (smoothC hS 2 (by decide))).sub (hS.continuous.mul cS₁)).sub hSt
  have cA : Continuous A := (hχ.continuous.mul VC.continuous).mul
    (((smoothC VC 4 (by decide)).neg.sub (smoothC VC 2 (by decide))).sub (UC.continuous.mul cV₁))
  have cT : Continuous T := (((hχt.mul (VC.continuous.pow 2)).div_const 2).sub
    ((hχ.continuous.mul (VC.continuous.pow 2)).mul cS₁)).add ((hχ.continuous.mul VC.continuous).mul cr)
  have cJ : Continuous J₁ := (((cχ₁.mul (VC.continuous.pow 3)).div_const 6).add
    (((hχ.continuous.mul (VC.continuous.pow 2)).mul cV₁).div_const 2))
  have cprod : Continuous (deriv (χ*U)) :=
    (hχ.mul UC).continuous_deriv (by norm_num)
  have cB : Continuous B := (((hχ.continuous.neg.mul ((smoothC VC 2 (by decide)).pow 2)).add
    ((hχ.continuous.add (continuous_const.mul (smoothC hχ 2 (by decide)))).mul (cV₁.pow 2)))).add
    ((((cprod.sub (smoothC hχ 4 (by decide))).sub (smoothC hχ 2 (by decide))).mul (VC.continuous.pow 2)).div_const 2)
  have cH : Continuous H :=
    (((cB.add cT).sub cJ).congr (fun x => by rw [Pi.sub_apply,Pi.add_apply,hj_eq]; ring))
  have support (x : ℝ) (hx : x∈({l,r} : Set ℝ)) : J x=0 := by
    dsimp only [J]
    rw [show χ x=0 by simpa only [iteratedDeriv_zero] using edges x hx 0 (by decide),zero_mul,zero_div]
  have zero : (∫ x in l..r,J₁ x)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => jd x) (cJ.intervalIntegrable l r),
      support l (by simp),support r (by simp),sub_self]
  have IB := actual_deep_wing_supported_form χ V U hχ VC U1 l r edges
  change (∫ x in l..r,A x)=(∫ x in l..r,B x) at IB
  change (∫ x in l..r,F x)=(∫ x in l..r,H x)
  simp_rw [f_eq]
  rw [intervalIntegral.integral_add (cA.intervalIntegrable l r) (cT.intervalIntegrable l r),IB,
    ←intervalIntegral.integral_add (cB.intervalIntegrable l r) (cT.intervalIntegrable l r)]
  simp_rw [hj_eq]
  rw [intervalIntegral.integral_add (cH.intervalIntegrable l r) (cJ.intervalIntegrable l r),zero,add_zero]

end KS.Stability
