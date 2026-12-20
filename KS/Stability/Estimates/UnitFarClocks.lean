import KS.Stability.Estimates.GeometricSchur
import KS.Stability.Clamped.DaviesFarWindow

open scoped BigOperators
namespace KS.Stability

/-- An absolute lower width makes the off-diagonal receiver matrix a
single bounded Schur contribution on every finite section. -/
theorem unit_far_clocks (W : ℝ) (hW : 24 ≤ W) :
    let K := fun i j : ℤ => if 2 ≤ (i-j).natAbs then
      Real.sqrt 2*Real.exp (-W*(((i-j).natAbs:ℝ)-1)/4) else 0
    (∀ i (J : Finset ℤ), ∑ j ∈ J,K i j ≤ 1) ∧
    (∀ j (I : Finset ℤ), ∑ i ∈ I,K i j ≤ 1) := by
  intro K
  have H (i j : ℤ) : K i j ≤ (1/4:ℝ)*(1/2:ℝ)^(i-j).natAbs := by
    dsimp only [K]
    split_ifs with h
    · let n := (i-j).natAbs
      have hn : (2:ℝ) ≤ n := by exact_mod_cast h
      have he : -W*((n:ℝ)-1)/4 ≤ -1*((n:ℝ)+3) := by
        nlinarith only [hn,mul_le_mul_of_nonneg_right hW (show 0 ≤ (n:ℝ)-1 by linarith)]
      have hex : Real.exp (-1) ≤ 1/2 := by
        rw [Real.exp_neg,one_div]
        apply (inv_le_inv₀ (Real.exp_pos (1:ℝ)) (by norm_num : (0:ℝ)<2)).mpr
        linarith [Real.add_one_le_exp (1:ℝ)]
      have he' : Real.exp (-1*((n:ℝ)+3)) = Real.exp (-1)^n*Real.exp (-1)^3 := by
        rw [mul_add,Real.exp_add,mul_comm (-1:ℝ) (n:ℝ),Real.exp_nat_mul]
        congr 1
        rw [← Real.exp_nat_mul]
        congr 1; ring
      have h := (Real.exp_le_exp.mpr he).trans_eq he'
      have h' := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hex n)
        (pow_le_pow_left₀ (Real.exp_pos _).le hex 3) (pow_nonneg (Real.exp_pos _).le 3) (by positivity)
      have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
      refine (mul_le_mul hs (h.trans h') (Real.exp_pos _).le (by norm_num)).trans_eq ?_
      ring
    · positivity
  obtain ⟨hl,hr⟩ := geometric_schur_clocks K (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num) H
  exact ⟨fun i J => (hl i J).trans (by norm_num),fun j I => (hr j I).trans (by norm_num)⟩

end KS.Stability
