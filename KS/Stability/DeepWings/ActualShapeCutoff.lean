import KS.Stability.DeepWings.ActualSupportedForm
open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Exact cutoff conversion from the true relative curvature under χ=ψ²
to the curvature used by the static wave certificate. All correction
terms vanish in the flat wing core. The relative velocity is free
at the endpoints. -/
theorem actual_deep_wing_shape_cutoff (ψ v : ℝ → ℝ)
    (Q : ContDiff ℝ 4 ψ) (V : ContDiff ℝ 3 v) (a b : ℝ)
    (ends : ∀ x∈({a,b} : Set ℝ),∀ j<4,iteratedDeriv j ψ x=0) :
    (∫ x in a..b,(iteratedDeriv 2 (ψ*v) x)^2)=
      ∫ x in a..b,(ψ x)^2*(iteratedDeriv 2 v x)^2+
        (2*(deriv ψ x)^2-4*ψ x*iteratedDeriv 2 ψ x)*(deriv v x)^2+
        ψ x*iteratedDeriv 4 ψ x*(v x)^2 := by
  let W := fun n : ℕ => iteratedDeriv n ψ
  let R := fun n : ℕ => iteratedDeriv n v
  let P := fun x => 2*ψ x*W 1 x*(R 1 x)^2+2*ψ x*W 2 x*v x*R 1 x+
    (W 1 x*W 2 x-ψ x*W 3 x)*(v x)^2
  let f := fun x => (iteratedDeriv 2 (ψ*v) x)^2
  let g := fun x => (ψ x)^2*(R 2 x)^2+
    (2*(deriv ψ x)^2-4*ψ x*W 2 x)*(deriv v x)^2+ψ x*W 4 x*(v x)^2
  have shift {z : ℝ → ℝ} {k n : ℕ} (H : ContDiff ℝ k z) (hn : n<k) (x : ℝ) :
      HasDerivAt (iteratedDeriv n z) (iteratedDeriv (n+1) z x) x := by
    rw [iteratedDeriv_succ]
    exact (H.differentiable_iteratedDeriv n (by exact_mod_cast hn) x).hasDerivAt
  have hd (x : ℝ) : HasDerivAt P (f x-g x) x := by
    have q := (Q.differentiable (by decide) x).hasDerivAt
    have z := (V.differentiable (by decide) x).hasDerivAt
    have q₁ := shift Q (show 1<4 by decide) x
    have q₂ := shift Q (show 2<4 by decide) x
    have q₃ := shift Q (show 3<4 by decide) x
    have z₁ := shift V (show 1<3 by decide) x
    have p := ((((q.const_mul 2).fun_mul q₁).fun_mul (z₁.fun_pow 2)).fun_add
      (((((q.const_mul 2).fun_mul q₂).fun_mul z).fun_mul z₁))).fun_add
      (((q₁.fun_mul q₂).fun_sub (q.fun_mul q₃)).fun_mul (z.fun_pow 2))
    have second : iteratedDeriv 2 (ψ*v) x= W 2 x*v x+2*W 1 x*R 1 x+ψ x*R 2 x := by
      have firstEq : deriv (ψ*v)=fun x => W 1 x*v x+ψ x*R 1 x := by
        funext y
        simpa only [W,R,iteratedDeriv_one] using
          (((Q.differentiable (by decide) y).hasDerivAt).mul ((V.differentiable (by decide) y).hasDerivAt)).deriv
      rw [iteratedDeriv_succ,iteratedDeriv_one,firstEq]
      have h := ((q₁.fun_mul z).fun_add (q.fun_mul z₁)).deriv
      change deriv (fun y => W 1 y*v y+ψ y*R 1 y) x=_ at h
      rw [h]
      dsimp only [W,R]
      simp only [iteratedDeriv_one]
      ring
    convert p using 1
    dsimp only [f,g]
    rw [second]
    dsimp only [W,R]
    simp only [iteratedDeriv_one]
    ring
  have C {z : ℝ → ℝ} {k n : ℕ} (H : ContDiff ℝ k z) (hn : n≤k) :
      Continuous (iteratedDeriv n z) := H.continuous_iteratedDeriv n (by exact_mod_cast hn)
  have cq := Q.continuous_deriv (by norm_num)
  have cv := V.continuous_deriv (by norm_num)
  have cg : Continuous g := ((((Q.continuous.pow 2).mul ((C V (show 2≤3 by decide)).pow 2)).add
    (((continuous_const.mul (cq.pow 2)).sub ((continuous_const.mul Q.continuous).mul (C Q (show 2≤4 by decide)))).mul (cv.pow 2))).add
      ((Q.continuous.mul (C Q (show 4≤4 by decide))).mul (V.continuous.pow 2)))
  have qp : ContDiff ℝ 3 (ψ*v) := (Q.of_le (by norm_num)).mul V
  have cf : Continuous f := (C qp (show 2≤3 by decide)).pow 2
  have K := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((cf.sub cg).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable a b) (cg.intervalIntegrable a b)] at K
  have edge (x : ℝ) (hx : x∈({a,b} : Set ℝ)) : P x=0 := by
    have e₀ : ψ x=0 := by simpa only [iteratedDeriv_zero] using ends x hx 0 (by decide)
    have e₁ : W 1 x=0 := ends x hx 1 (by decide)
    have e₂ : W 2 x=0 := ends x hx 2 (by decide)
    have e₃ : W 3 x=0 := ends x hx 3 (by decide)
    simp only [P,e₀,e₁,e₂,e₃,mul_zero,zero_mul,sub_self,add_zero]
  rw [edge a (by simp),edge b (by simp),sub_self] at K
  exact sub_eq_zero.mp K

end KS.Stability
