import KS.Stability.ShockProfiles.SeriesCoefficientMass
open Finset
namespace KS.Stability
/-- The spatial decay exponent of the monomial of degree n+1 whose
holomorphic index is k. -/
noncomputable def shockMode (z : ℂ) (n : ℕ) (k : Fin (n+2)) : ℂ :=
  (k.val:ℂ)*z+((n+1-k.val:ℕ):ℂ)*star z
noncomputable def shockDen (ε : ℝ) (z : ℂ) (n : ℕ) (k : Fin (n+2)) : ℂ :=
  let b := shockMode z n k
  2*(1+b^3+(ε:ℂ)*b)

def shockBin {n : ℕ} (i : Fin n) (s : Fin (i.val+2)) (t : Fin (n-1-i.val+2)) : Fin (n+2) :=
  ⟨s.val+t.val,by have := i.isLt;have := s.isLt;have := t.isLt;omega⟩

noncomputable def shockCoefficients (ε : ℝ) (z : ℂ) (n : ℕ) (k : Fin (n+2)) : ℂ :=
  if n=0 then 1 else
    (∑ i : Fin n,∑ s,∑ t,if shockBin i s t=k then
      shockCoefficients ε z i.val s*shockCoefficients ε z (n-1-i.val) t else 0)/
      shockDen ε z n k
termination_by n
decreasing_by all_goals have := i.isLt;omega

/-- Exact triangular convolution of the stable profile at any positive row. -/
theorem shock_series_actual_mass_step (ε : ℝ) (z : ℂ) (n : ℕ) (nz : n≠0)
    (den : ∀ k,5*(n:ℝ)≤‖shockDen ε z n k‖) :
    let A := shockRowMass (shockCoefficients ε z)
    5*(n:ℝ)*A n≤∑ j∈range n,A j*A (n-1-j) := by
  let u := shockCoefficients ε z
  let A := shockRowMass u
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let row := fun (i : Fin n) (k : Fin (n+2)) => ∑ s,∑ t,if shockBin i s t=k then u i.val s*u (n-1-i.val) t else 0
  have each (k : Fin (n+2)) : 5*(n:ℝ)*‖u n k‖≤∑ i : Fin n,‖row i k‖ := by
    have nd : 0<‖shockDen ε z n k‖ := (mul_pos (by norm_num) np).trans_le (den k)
    have recur : u n k=(∑ i : Fin n,row i k)/shockDen ε z n k := by
      conv_lhs => dsimp only [u]; rw [shockCoefficients,ite_eq_right nz]
    rw [recur,norm_div]
    calc _ ≤ ‖shockDen ε z n k‖*(‖∑ i : Fin n,row i k‖/‖shockDen ε z n k‖) :=
              mul_le_mul_of_nonneg_right (den k) (by positivity)
         _ = ‖∑ i : Fin n,row i k‖ := by field_simp
         _ ≤ _ := norm_sum_le ..
  let B := fun i : ℕ => ∑ s,‖u i s‖
  have raw : 5*(n:ℝ)*B n≤∑ i : Fin n,B i.val*B (n-1-i.val) := by
    dsimp only [B]
    rw [mul_sum]
    apply (sum_le_sum (fun k _ => each k)).trans
    rw [sum_comm]
    exact sum_le_sum (fun i _ => shock_series_row_product (u i.val) (u (n-1-i.val)) (shockBin i))
  have lift := mul_le_mul_of_nonneg_right raw (show 0≤(1/2:ℝ)^(n+1) by positivity)
  change 5*(n:ℝ)*(B n*(1/2:ℝ)^(n+1))≤_
  rw [←mul_assoc]
  apply lift.trans_eq
  rw [sum_mul,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl;intro i _
  have split : n+1=(i.val+1)+(n-1-i.val+1) := by have := i.isLt;omega
  rw [split,pow_add]
  dsimp only [A,shockRowMass,B];ring
/-- All shooting coefficients are actual values of the specified stable
recursion. Only the finite low-mode enclosure remains at the entrance. -/
theorem shock_series_actual_recursion (ε : ℝ) (z : ℂ)
    (low : ∀ n<4,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (den : ∀ n : ℕ,4≤n → ∀ k,5*(n:ℝ)≤‖shockDen ε z n k‖) :
    ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n := by
  apply shock_series_all_layers _ (fun n => by dsimp only [shockRowMass];positivity) low
  intro n big
  exact shock_series_actual_mass_step ε z n (by omega) (den n big)


end KS.Stability
