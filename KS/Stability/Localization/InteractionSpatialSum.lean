import KS.Stability.Localization.InteractionSpacePair
open Set MeasureTheory
namespace KS.Stability
/-- Each upper bound is paid on the same real enlarged interval. This
computes the spatial costs multiplying the primitive and slope weights. -/
theorem local_interaction_spatial_sum (u : ℕ→ℝ→ℝ) (cu : ∀ i≤2,Continuous (u i))
    {l h a d ℓ e b : ℝ} (lh : l≤h) (al : a≤l) (hd : h≤d)
    (asl : a≤l+ℓ) (hsd : h+ℓ≤d) (ep : 0≤e) (bp : 0≤b) :
    let Z := fun i x => |u i (x+ℓ)|+|u i x|
    let f := fun i j x => Z i x*Z j x
    let V := fun x => |u 0 (x+ℓ)|^3+|u 0 x|^3
    let M := fun i => ∫ x in a..d,(u i x)^2
    let N := fun i => Real.sqrt (M i)
    let K := ∫ x in a..d,|u 0 x|^3
    let S := fun x => (3*b/2)*f 0 2 x+2*f 1 2 x+(e/2)*f 0 1 x
    let T := fun x => b^2*f 0 2 x+2*b*f 1 2 x+e*b*f 0 1 x+f 2 2 x+e*f 1 1 x+(b/3)*V x
    (∫ x in l..h,S x)≤6*b*(N 0*N 2)+8*(N 1*N 2)+2*e*(N 0*N 1) ∧
    (∫ x in l..h,T x)≤4*b^2*(N 0*N 2)+8*b*(N 1*N 2)+4*e*b*(N 0*N 1)+4*M 2+4*e*M 1+(2*b/3)*K := by
  intro Z f V M N K S T
  have cz (i : ℕ) (hi : i≤2) : Continuous (Z i) :=
    ((cu i hi).comp (continuous_id.add continuous_const)).abs.add (cu i hi).abs
  have cf (i j : ℕ) (hi : i≤2) (hj : j≤2) : Continuous (f i j) := (cz i hi).mul (cz j hj)
  have c₀ := cu 0 (by decide)
  have cv : Continuous V := (((c₀.comp (continuous_id.add continuous_const)).abs.pow 3)).add (c₀.abs.pow 3)
  have p (i j : ℕ) (hi : i≤2) (hj : j≤2) : (∫ x in l..h,f i j x)≤4*N i*N j :=
    local_shifted_pair_product (u i) (u j) (cu i hi) (cu j hj) lh al hd asl hsd
  have q (i : ℕ) (hi : i≤2) : (∫ x in l..h,f i i x)≤4*M i := by
    simpa only [f,Z,M,pow_two] using (local_shifted_pair_square (u i) (cu i hi) lh al hd asl hsd)
  have vlim : (∫ x in l..h,V x)≤2*K := by
    have H := local_shifted_nonnegative (fun x => |u 0 x|^3) (c₀.abs.pow 3) (fun x => pow_nonneg (abs_nonneg _) 3) lh al hd asl hsd
    simpa only [V,K,add_comm] using H
  have f02 := cf 0 2 (by decide) (by decide)
  have f12 := cf 1 2 (by decide) (by decide)
  have f01 := cf 0 1 (by decide) (by decide)
  have f22 := cf 2 2 (by decide) (by decide)
  have f11 := cf 1 1 (by decide) (by decide)
  have plus (A B : ℝ→ℝ) (ha : Continuous A) (hb : Continuous B) :
      (∫ x in l..h,A x+B x)=(∫ x in l..h,A x)+(∫ x in l..h,B x) :=
    intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)
  constructor
  · dsimp only [S]
    repeat' rw [plus _ _ (by fun_prop) (by fun_prop)]
    simp only [intervalIntegral.integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (p 0 2 (by decide) (by decide)) bp,
      p 1 2 (by decide) (by decide),mul_le_mul_of_nonneg_left (p 0 1 (by decide) (by decide)) ep]
  · dsimp only [T]
    repeat' rw [plus _ _ (by fun_prop) (by fun_prop)]
    simp only [intervalIntegral.integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (p 0 2 (by decide) (by decide)) (sq_nonneg b),
      mul_le_mul_of_nonneg_left (p 1 2 (by decide) (by decide)) bp,mul_le_mul_of_nonneg_left (p 0 1 (by decide) (by decide)) (mul_nonneg ep bp),
      q 2 (by decide),mul_le_mul_of_nonneg_left (q 1 (by decide)) ep,mul_le_mul_of_nonneg_left vlim bp]
end KS.Stability