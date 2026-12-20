import KS.Stability.Ritz.SharpPrimitive
open MeasureTheory Set
namespace KS.Stability
/-- Uniform dual bounds for both true free-trace rows, for the even and
odd exponents separately. These give the first and third moments in the
finite-support rank tail used by the script. -/
theorem shock_ritz_rank_tail_rows (g : ℝ→ℝ) (gm : MemLp g 2 ritzHalfMeasure)
    {x : ℝ} (xp : 0≤x) (odd : Bool) :
    let j : ℕ:=if odd then 1 else 0
    let N:=Real.sqrt (∫ s,(g s)^2 ∂ritzHalfMeasure)
    |x^j*(∫ s,ritzRamp x s*g s ∂ritzHalfMeasure)|≤(1+x^3)*N ∧
    |∫ s,ritzStep x s*g s ∂ritzHalfMeasure|≤(1+x)*N:=by
  intro j N
  let R:=∫ s,ritzRamp x s*g s ∂ritzHalfMeasure
  let S:=∫ s,ritzStep x s*g s ∂ritzHalfMeasure
  let E:=∫ s,(g s)^2 ∂ritzHalfMeasure
  have E0 : 0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have N0 : 0≤N:=Real.sqrt_nonneg _
  have N2 : N^2=E:=Real.sq_sqrt E0
  obtain ⟨r,s⟩:=shock_ritz_sharp_primitive g gm xp
  change R^2≤x^3/3*E at r
  change S^2≤x*E at s
  have weight : (x^j)^2*(x^3/3)≤(1+x^3)^2:=by
    cases odd with
    | false=>dsimp only [j];norm_num;nlinarith only [pow_nonneg xp 3,sq_nonneg (x^3)]
    | true=>
      dsimp only [j];norm_num
      rcases le_total x 1 with q|q
      · have x5:=pow_le_one₀ xp q (n:=5)
        nlinarith only [x5,pow_nonneg xp 3,sq_nonneg (x^3)]
      · have x5:=pow_le_pow_right₀ q (show 5≤6 by decide)
        nlinarith only [x5,pow_nonneg xp 3]
  have rs : (x^j*R)^2≤((1+x^3)*N)^2:=by
    rw [mul_pow,mul_pow,N2]
    exact (mul_le_mul_of_nonneg_left r (sq_nonneg (x^j))).trans ((mul_le_mul_of_nonneg_right weight E0) |> fun z=>by linarith only [z])
  have ss : S^2≤((1+x)*N)^2:=by
    rw [mul_pow,N2];exact s.trans (mul_le_mul_of_nonneg_right (by nlinarith only [xp,sq_nonneg x]) E0)
  exact ⟨(sq_le_sq.mp rs).trans_eq (abs_of_nonneg (by positivity)),(sq_le_sq.mp ss).trans_eq (abs_of_nonneg (by positivity))⟩
end KS.Stability