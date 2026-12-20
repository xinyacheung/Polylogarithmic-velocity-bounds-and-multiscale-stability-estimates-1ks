import KS.Stability.ShockProfiles.SeriesFactoredDenominator
open Complex
namespace KS.Stability
/-- Uniform rigorous bounds for all twelve bins of degrees two through
four. In the mixed quadratic bin we only need the weaker 19/5. -/
theorem shock_series_finite_divisors {ε r : ℝ} (ep : 0≤ε) (rl : 99/100≤r) (root : r^3+ε*r=1) :
    let h := Real.sqrt (3*r^2+4*ε)/2
    let z : ℂ := ⟨r/2,h⟩
    (∀ k : Fin 3,(if k.val=1 then (19/5:ℝ) else 13)≤‖shockDen ε z 1 k‖) ∧
    (∀ k : Fin 4,(10:ℝ)≤‖shockDen ε z 2 k‖) ∧
    (∀ k : Fin 5,(15:ℝ)≤‖shockDen ε z 3 k‖) := by
  intro h z
  have price (n : ℕ) (k : Fin (n+2)) (v : ℝ) :
      let N := (n:ℝ)+1
      let J := 2*(k.val:ℝ)-N
      v^2≤4*(49/200:ℝ)^3*((N+2)^2+3*J^2)*((N-1)^2+3*(J-1)^2)*((N-1)^2+3*(J+1)^2) →
      v≤‖shockDen ε z n k‖ := by
    intro N J bound
    have H := shock_series_factored_denominator ep rl root N J
    have kn : k.val≤n+1 := by have := k.isLt;omega
    have exactMode : shockMode z n k=⟨N*r/2,J*h⟩ := by
      apply Complex.ext <;> simp [shockMode,z,Complex.mul_re,Complex.mul_im,N,J,Nat.cast_sub kn] <;> ring
    change v≤‖2*(1+(shockMode z n k)^3+(ε:ℂ)*shockMode z n k)‖
    rw [exactMode]
    exact le_of_not_gt (fun contra => (not_lt_of_ge (bound.trans H)) (pow_lt_pow_left₀ contra (norm_nonneg _) (by decide)))
  refine ⟨fun k=>price 1 k _ ?_,fun k=>price 2 k _ ?_,fun k=>price 3 k _ ?_⟩ <;> fin_cases k <;> norm_num
end KS.Stability