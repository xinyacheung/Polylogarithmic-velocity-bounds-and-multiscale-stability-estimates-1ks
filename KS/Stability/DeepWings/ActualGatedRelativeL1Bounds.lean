import KS.Stability.DeepWings.ActualMinimizerL1

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- At the activated physical phase the same weighted residual
L¹ has the two bounds needed for parameter motion. The square
comparison may be restricted to the active set. -/
theorem actual_deep_wing_gated_relative_L1_bounds (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t l r W D g J : ℝ} (tp : 0<t)
    (lr : l≤r) (Wp : 0≤W) (Dp : 0≤D) (gp : g∈Icc (0:ℝ) 1) (Jp : 0≤J)
    (ψ S : ℝ→ℝ) (cp : Continuous ψ) (cs : Continuous S)
    (width : (∫ x in l..r,(ψ x)^2)≤W) :
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x=>U x-S x
    let X:=g*(∫ x in l..r,(ψ x)^2*|V x|)
    (∀ x∈Icc l r,ψ x≠0 → |V x|≤D) →
    (0<g → (∫ x in l..r,(ψ x)^2*(V x)^2/2)≤J) →
    X≤D*W ∧ X^2≤(2*W)*J := by
  intro U V X cap cmp
  let Y := ∫ x in l..r,(ψ x)^2*|V x|
  have yp : 0≤Y := intervalIntegral.integral_nonneg lr (fun _ _=>mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have vc : Continuous V := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous.sub cs
  have int : IntervalIntegrable (fun x=>(ψ x)^2*|V x|) volume l r :=
    ((cp.pow 2).mul vc.abs).intervalIntegrable l r
  have xY : X≤Y := mul_le_of_le_one_left yp gp.2
  have Xp : 0≤X := mul_nonneg gp.1 yp
  have yc : Y≤D*W := by
    calc
      _ ≤ ∫ x in l..r,D*(ψ x)^2 := by
        apply intervalIntegral.integral_mono_on lr int (((cp.pow 2).const_mul D).intervalIntegrable l r)
        intro x hx
        by_cases nz : ψ x=0
        · simp [Pi.pow_apply,nz]
        · exact (mul_le_mul_of_nonneg_left (cap x hx nz) (sq_nonneg (ψ x))).trans_eq (mul_comm ..)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left width Dp
  refine ⟨xY.trans yc,?_⟩
  rcases gp.1.eq_or_lt with hz|pos
  · have eq : X=0 := by dsimp only [X]; rw [←hz,zero_mul]
    rw [eq,zero_pow (by decide : (2:ℕ)≠0)]
    exact mul_nonneg (mul_nonneg (by norm_num) Wp) Jp
  have compare := cmp pos
  rw [intervalIntegral.integral_div] at compare
  have bnd : (∫ x in l..r,(ψ x)^2*(V x)^2)≤2*J := by linarith only [compare]
  have C := actual_deep_wing_minimizer_L1_of_centered_square φ hφ tp lr Wp
    (show 0≤2*J by positivity) ψ S S cp cs cs width le_rfl bnd
  have hi := pow_le_pow_left₀ Xp (xY.trans C) 2
  have H : (Real.sqrt W*Real.sqrt (2*J))^2=(2*W)*J := by
    rw [mul_pow,Real.sq_sqrt Wp,Real.sq_sqrt (show 0≤2*J by positivity)]
    ring
  exact hi.trans_eq H


end KS.Stability
