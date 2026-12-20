import KS.Stability.ShockProfiles.SeriesFactoredDenominator
open Complex
namespace KS.Stability
theorem shock_series_resonance {ε r : ℝ} (ep : 0≤ε) (rp : 0<r) (root : r^3+ε*r=1) :
    let h := Real.sqrt (3*r^2+4*ε)/2
    let z : ℂ := ⟨r/2,h⟩
    (∀ k,shockDen ε z 0 k=0) ∧ ∀ n : ℕ,0<n → ∀ k,shockDen ε z n k≠0 := by
  intro h z
  have fact (n : ℕ) (k : Fin (n+2)) :
      shockDen ε z n k=2*(shockMode z n k+(r:ℂ))*(shockMode z n k-z)*(shockMode z n k-star z) := by
    dsimp only [shockDen];rw [shock_series_cubic_factor ep root];ring
  constructor
  · intro k;fin_cases k <;> rw [fact] <;> norm_num [shockMode]
  · intro n hn k
    have kn : k.val≤n+1 := by have := k.isLt;omega
    have nn : 0<(n:ℝ) := by exact_mod_cast hn
    have re : (shockMode z n k).re=((n:ℝ)+1)*(r/2) := by
      simp [shockMode,z,Complex.mul_re,Nat.cast_sub kn];ring
    have nr := mul_pos nn rp
    rw [fact];apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) _) _) _
    · intro H;have := congrArg Complex.re H
      simp only [Complex.add_re,re,Complex.ofReal_re,Complex.zero_re] at this;nlinarith
    · intro H;have := congrArg Complex.re H
      simp only [Complex.sub_re,re,z,Complex.zero_re] at this;nlinarith
    · intro H;have := congrArg Complex.re H
      simp only [Complex.sub_re,re,z,Complex.star_def,Complex.conj_re,Complex.zero_re] at this;nlinarith
end KS.Stability