import KS.Stability.Localization.InteractionNaturalPrices
namespace KS.Stability
/-- Fixed old caps cost only logarithmically many spatial layers.
The coefficient K is chosen before both physical scales and caps. -/
theorem local_interaction_log_depth (α : ℝ) (ap : 0≤α) :
    ∃ K : ℝ,1≤K ∧ ∀ {A B T : ℝ},1≤A → 1≤B → 0≤T → T≤B^(3/2:ℝ) →
    ∃ n : ℕ,B⁻¹*(T*A)+α*(T*(2*B*A^2))≤(2:ℝ)^n ∧ (n:ℝ)≤K*(1+Real.log (2+A+B)) := by
  let C := 1+2*α
  have c1 : 1≤C := by dsimp [C]; linarith
  have cp := zero_lt_one.trans_le c1
  have ln := Real.log_pos (by norm_num : (1:ℝ)<2)
  let K := 1+(Real.log C+5)/Real.log 2
  have lc := Real.log_nonneg c1
  have k1 : 1≤K := by dsimp [K]; linarith only [div_nonneg (by linarith only [lc] : 0≤Real.log C+5) ln.le]
  refine ⟨K,k1,?_⟩
  intro A B T a1 b1 tp hist
  let X := 2+A+B
  have xp : 1≤X := by dsimp [X]; linarith only [a1,b1]
  have x0 := zero_lt_one.trans_le xp
  have b0 := zero_lt_one.trans_le b1
  have ax : A≤X := by dsimp [X]; linarith only [b1]
  have bx : B≤X := by dsimp [X]; linarith only [a1]
  have a0 := zero_le_one.trans a1
  have sq : T≤X^2 := by
    have H := Real.rpow_le_rpow_of_exponent_le b1 (by norm_num : (3/2:ℝ)≤2)
    rw [Real.rpow_two] at H
    exact hist.trans (H.trans (pow_le_pow_left₀ b0.le bx _))
  have small : B⁻¹*(T*A)≤X^5 := by
    have iv : B⁻¹≤1 := (inv_le_one₀ b0).mpr b1
    have H := mul_le_mul iv (mul_le_mul sq ax a0 (sq_nonneg _)) (mul_nonneg tp a0) zero_le_one
    apply H.trans; rw [one_mul]
    calc X^2*X=X^3 := by ring
         _≤X^5 := pow_le_pow_right₀ xp (by decide)
  have large : T*(2*B*A^2)≤2*X^5 := by
    calc _≤X^2*(2*X*X^2) := by gcongr
         _=_ := by ring
  have seed : B⁻¹*(T*A)+α*(T*(2*B*A^2))≤C*X^5 := by dsimp only [C]; nlinarith only [small,mul_le_mul_of_nonneg_left large ap]
  have lx := Real.log_nonneg xp
  let q := (Real.log C+5*Real.log X)/Real.log 2
  have qp : 0≤q := div_nonneg (by linarith only [lc,lx]) ln.le
  let n := ⌈q⌉₊
  have nq : q≤(n:ℝ) := Nat.le_ceil q
  refine ⟨n,seed.trans ?_,?_⟩
  · apply (Real.log_le_log_iff (mul_pos cp (pow_pos x0 _)) (by positivity)).mp
    rw [Real.log_mul cp.ne' (pow_ne_zero _ x0.ne'),Real.log_pow,Real.log_pow]
    exact (div_le_iff₀ ln).mp nq
  · have H : (n:ℝ)≤q+1 := (Nat.ceil_lt_add_one qp).le
    apply H.trans
    dsimp only [q,K,X] at *
    field_simp [ln.ne']
    nlinarith only [mul_nonneg lc lx,mul_nonneg ln.le lx]
end KS.Stability