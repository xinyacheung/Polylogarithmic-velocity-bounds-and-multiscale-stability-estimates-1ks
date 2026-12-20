import KS.Stability.ShockProfiles.SeriesCharacters
open Complex Finset
namespace KS.Stability
/-- Each homogeneous degree of the integrated cubic ODE, evaluated at
the same physical spatial point. The degree-one kernel is explicit. -/
theorem shock_series_quadratic_equation (ε : ℝ) (z ζ : ℂ) (x : ℝ)
    (null : ∀ k,shockDen ε z 0 k=0)
    (nonzero : ∀ n : ℕ,0<n → ∀ k,shockDen ε z n k≠0) (n : ℕ) :
    let S := fun j n => shockSpatialLayer ε z ζ j n x
    2*(S 0 n-S 3 n-(ε:ℂ)*S 1 n)=∑ i : Fin n,S 0 i.val*S 0 (n-1-i.val) := by
  intro S
  let c := shockCoefficients ε z
  let e := shockCharacter z ζ x
  let row := fun (i : Fin n) (k : Fin (n+2)) => ∑ s,∑ t,if shockBin i s t=k then
    c i.val s*c (n-1-i.val) t else 0
  have one (k : Fin (n+2)) : c n k*shockDen ε z n k=∑ i : Fin n,row i k := by
    by_cases zero : n=0
    · subst n; simp [null]
    · change shockCoefficients ε z n k*_=_
      rw [shockCoefficients,ite_eq_right zero,div_mul_cancel₀ _ (nonzero n (Nat.pos_of_ne_zero zero) k)]
  calc 2*(S 0 n-S 3 n-(ε:ℂ)*S 1 n) = ∑ k : Fin (n+2),c n k*shockDen ε z n k*e n k := by
          dsimp only [S]
          simp only [shock_series_layer_character,pow_zero,pow_one,mul_one,mul_sum,←sum_sub_distrib]
          apply sum_congr rfl;intro k _;dsimp only [c,e,shockDen];ring
       _ = ∑ i : Fin n,∑ k : Fin (n+2),row i k*e n k := by
          simp_rw [one,sum_mul];rw [sum_comm]
       _ = _ := sum_congr rfl (fun i _ => shock_series_evaluate_bin_product ε z ζ x i)
end KS.Stability
