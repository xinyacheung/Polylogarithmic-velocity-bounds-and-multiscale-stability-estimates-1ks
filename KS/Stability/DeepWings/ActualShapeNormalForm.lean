import KS.Stability.DeepWings.ActualShapeCutoff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- All four cutoff derivatives in the relative generator combine before
the wave form is applied. The remaining gradient shell is exactly
6(ψ')²|v'|²; neither ψψ'''' nor ψψ'' multiplies the mass. -/
theorem actual_deep_wing_shape_normal_form (ψ v : ℝ → ℝ)
    (Q : ContDiff ℝ 4 ψ) (V : ContDiff ℝ 3 v) (a b : ℝ)
    (ends : ∀ x∈({a,b} : Set ℝ),∀ j<4,iteratedDeriv j ψ x=0) :
    let χ := ψ*ψ
    let F := ψ*v
    (∫ x in a..b,-χ x*(iteratedDeriv 2 v x)^2+
      (χ x+2*iteratedDeriv 2 χ x)*(deriv v x)^2-
      (iteratedDeriv 4 χ x+iteratedDeriv 2 χ x)*(v x)^2/2) =
    ∫ x in a..b,-(iteratedDeriv 2 F x)^2+(deriv F x)^2+
      6*(deriv ψ x)^2*(deriv v x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(v x)^2 := by
  intro χ F
  let W := fun j : ℕ => iteratedDeriv j ψ
  let P := fun x => ψ x*deriv ψ x*(v x)^2
  let B := fun x => (ψ x)^2*(iteratedDeriv 2 v x)^2+
    (2*(deriv ψ x)^2-4*ψ x*W 2 x)*(deriv v x)^2+ψ x*W 4 x*(v x)^2
  have intB : (∫ x in a..b,(iteratedDeriv 2 F x)^2)=∫ x in a..b,B x := by
    simpa only [B,F,zero_mul,zero_add] using actual_deep_wing_shape_cutoff ψ v Q V a b ends
  have c2 (x : ℝ) : iteratedDeriv 2 χ x=2*ψ x*W 2 x+2*(deriv ψ x)^2 := by
    have q : ContDiff ℝ 2 ψ := Q.of_le (by norm_num)
    dsimp only [χ]
    rw [iteratedDeriv_mul q.contDiffAt q.contDiffAt]
    norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,W]
    ring
  have c4 (x : ℝ) : iteratedDeriv 4 χ x=2*ψ x*W 4 x+8*deriv ψ x*W 3 x+6*(W 2 x)^2 := by
    dsimp only [χ]
    rw [iteratedDeriv_mul Q.contDiffAt Q.contDiffAt]
    norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,W]
    rw [show Nat.choose 4 2=6 by decide]
    ring
  let A := fun x => (deriv F x)^2-(ψ x)^2*(deriv v x)^2+ψ x*W 2 x*(v x)^2
  have dh (x : ℝ) : HasDerivAt P (A x) x := by
    have q := (Q.differentiable (by decide) x).hasDerivAt
    have Q₂ : ContDiff ℝ 2 ψ := Q.of_le (by norm_num)
    have d := (Q₂.differentiable_deriv_two x).hasDerivAt
    have z := (V.differentiable (by decide) x).hasDerivAt
    have p := (q.fun_mul d).fun_mul (z.fun_pow 2)
    have Fd : deriv F x=deriv ψ x*v x+ψ x*deriv v x := (q.mul z).deriv
    have X : iteratedDeriv 2 ψ x=deriv (deriv ψ) x := by rw [iteratedDeriv_succ,iteratedDeriv_one]
    convert p using 1
    dsimp only [A,W]
    rw [Fd,X]
    ring
  have cv := V.continuous_deriv (by norm_num)
  have cq := Q.continuous_deriv (by norm_num)
  have cW (i : ℕ) (hi : i≤4) : Continuous (W i) := Q.continuous_iteratedDeriv i (by exact_mod_cast hi)
  have v₂ := V.continuous_iteratedDeriv (m:=2) (by norm_num)
  have Fc : ContDiff ℝ 3 F := (Q.of_le (by norm_num)).mul V
  have cF₁ := Fc.continuous_deriv (by norm_num)
  have cF₂ := Fc.continuous_iteratedDeriv (m:=2) (by norm_num)
  have cW2 := cW 2 (by decide)
  have cW3 := cW 3 (by decide)
  have cW4 := cW 4 (by decide)
  have cA : Continuous A := by dsimp only [A]; fun_prop
  have cB : Continuous B := by dsimp only [B]; fun_prop
  have zero (x : ℝ) (hx : x∈({a,b} : Set ℝ)) : P x=0 := by
    have h := ends x hx 0 (by decide)
    simp [P,show ψ x=0 by simpa only [iteratedDeriv_zero] using h]
  have intA := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dh x) (cA.intervalIntegrable a b)
  rw [zero a (by simp),zero b (by simp),sub_self] at intA
  let C := fun x => (deriv F x)^2+6*(deriv ψ x)^2*(deriv v x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*W 3 x+3*(W 2 x)^2)*(v x)^2
  have cC : Continuous C := by dsimp only [C]; fun_prop
  calc
    _ = ∫ x in a..b,-B x+C x-A x := by
      apply intervalIntegral.integral_congr
      intro x _
      change -χ x*(iteratedDeriv 2 v x)^2+(χ x+2*iteratedDeriv 2 χ x)*(deriv v x)^2-
        (iteratedDeriv 4 χ x+iteratedDeriv 2 χ x)*(v x)^2/2=-B x+C x-A x
      rw [c2,c4]
      dsimp only [A,B,C,χ,W,Pi.mul_apply,zero_mul,zero_add]
      ring
    _ = ∫ x in a..b,-(iteratedDeriv 2 F x)^2+C x := by
      have Lint : IntervalIntegrable (fun x => -B x+C x) volume a b := (cB.neg.add cC).intervalIntegrable a b
      have IB : IntervalIntegrable (fun x => -B x) volume a b := cB.neg.intervalIntegrable a b
      have IF : IntervalIntegrable (fun x => -(iteratedDeriv 2 F x)^2) volume a b :=
        (cF₂.pow 2).neg.intervalIntegrable a b
      have IC : IntervalIntegrable C volume a b := cC.intervalIntegrable a b
      rw [intervalIntegral.integral_sub Lint (cA.intervalIntegrable a b),intA,sub_zero,
        intervalIntegral.integral_add IB IC,intervalIntegral.integral_add IF IC,
        intervalIntegral.integral_neg,intervalIntegral.integral_neg,intB]
    _ = _ := by apply intervalIntegral.integral_congr; intro x _; dsimp only [C,W]; ring

end KS.Stability
