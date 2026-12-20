import KS.Stability.Ritz.TrueModes
open Complex Finset
namespace KS.Stability
theorem ritz_true_mode_good (ε : ℝ) (z ζ : ℂ) (cap : ‖z‖≤101/100) (n : ℕ) :
    ∀ u∈ritzTrueLayer ε z ζ n,u.Good n z.re := by
  cases n with
  | zero =>
    intro u hu;simp [ritzTrueLayer] at hu;subst u;simp [RitzMode.Good]
  | succ n =>
    intro u hu
    obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hu
    have ku : k.val≤n+1 := by have := k.isLt;omega
    have A : (k.val:ℝ)+(n+1-k.val:ℕ)=(n:ℝ)+1 := by push_cast [Nat.cast_sub ku];ring
    constructor
    · simp [ritzTrueMode,shockMode,Complex.mul_re];nlinarith only [congrArg (fun v : ℝ=>v*z.re) A]
    · change ‖(k.val:ℂ)*z+((n+1-k.val:ℕ):ℂ)*star z‖≤_
      apply (norm_add_le ..).trans
      simp only [norm_mul,Complex.norm_natCast,norm_star,Nat.cast_succ]
      nlinarith only [A,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg k.val : (0:ℝ)≤k.val),mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (n+1-k.val) : (0:ℝ)≤(n+1-k.val:ℕ))]
end KS.Stability
