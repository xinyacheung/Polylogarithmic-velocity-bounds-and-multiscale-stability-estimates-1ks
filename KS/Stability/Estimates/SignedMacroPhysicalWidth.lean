import KS.Stability.Estimates.SignedMacroPhysicalSchur
open Real
namespace KS.Stability

/-- A fixed multiple of the physical drift distance suffices for both
the far blocks and the cutoff. The constant does not depend on age,
amplitude, mesh, number of spatial cells, or terminal vector. -/
theorem signed_macro_physical_width {V T k Γ gain F : ℝ}
    (_v : 0 ≤ V) (t : 0 ≤ T) (hk : 1 ≤ k) (cube : k^3 = 2*V)
    (rate : 1 ≤ Γ) (f : 0 ≤ F) (logF : Real.log (1+F) ≤ Γ*k^4*T)
    (budget : gain ≤ Γ*k^4*T) (large : 2*Real.log 18 ≤ gain) :
    let W := 4096*Γ*(V*T)
    let ℓ := W/4
    Γ*k^4*T+gain+Real.log 2 ≤ k*ℓ ∧
    1032*k^4*T ≤ k*W ∧ 8*Γ*k^4*T ≤ k*W ∧
    9*(Real.exp (-gain)+F*Real.exp (-(k*W)/16)) ≤ Real.exp (-gain/2) := by
  intro W ℓ
  have E : 0 ≤ k^4*T := mul_nonneg (by positivity) t
  have G := mul_le_mul_of_nonneg_right rate E
  have wid : k*W=2048*(Γ*k^4*T) := by
    dsimp only [W]
    rw [pow_succ k 3,cube]
    ring
  have log2 : Real.log 2 ≤ Real.log 18 := Real.log_le_log (by norm_num) (by norm_num)
  have lp : 0 ≤ Real.log 18 := Real.log_nonneg (by norm_num)
  have logBounds : Real.log (1+F) - k*W/16 ≤ -gain := by rw [wid]; nlinarith only [logF,budget,large,lp]
  have paid : F*Real.exp (-(k*W)/16) ≤ Real.exp (-gain) := by
    calc
      _ ≤ (1+F)*Real.exp (-(k*W)/16) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (Real.log (1+F) - k*W/16) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by linarith : 0<1+F)]; congr 2; ring
      _ ≤ _ := Real.exp_le_exp.mpr logBounds
  have shrink : (18:ℝ)*Real.exp (-gain) ≤ Real.exp (-gain/2) := by
    calc
      _ = Real.exp (Real.log 18 + -gain) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<18)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [large])
  refine ⟨?_,?_,?_,by linarith only [paid,shrink]⟩
  · dsimp only [ℓ]; rw [←mul_div_assoc,wid]; linarith only [budget,large,log2,lp]
  · rw [wid]; nlinarith only [G,E]
  · rw [wid]; nlinarith only [G,E]

end KS.Stability
