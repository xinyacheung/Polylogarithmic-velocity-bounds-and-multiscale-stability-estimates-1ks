import KS.Stability.Ritz.PowerTail
open Complex
namespace KS.Stability
structure RitzMode where
  coeff : ℂ
  decay : ℂ
namespace RitzMode
noncomputable def prod (a b : RitzMode) : RitzMode := ⟨a.coeff*b.coeff,a.decay+b.decay⟩
noncomputable def eval (a : RitzMode) (x : ℝ) (j : ℕ) :=
  a.coeff*(-a.decay)^j*Complex.exp (-a.decay*(x:ℂ))
def Good (u : RitzMode) (n : ℕ) (rate : ℝ) := u.decay.re=n*rate ∧ ‖u.decay‖≤(101/100:ℝ)*n
theorem prod_good {u v : RitzMode} {n m : ℕ} {rate : ℝ} (a : u.Good n rate) (b : v.Good m rate) :
    (u.prod v).Good (n+m) rate := by
  constructor
  · simp [prod,a.1,b.1,add_mul]
  · dsimp [prod];push_cast;exact (norm_add_le ..).trans (by linarith [a.2,b.2])
theorem eval_prod (u v : RitzMode) (x : ℝ) :
    (u.prod v).eval x 0=u.eval x 0*v.eval x 0 := by
  dsimp [prod,eval];rw [show -(u.decay+v.decay)*(x:ℂ) = -u.decay*x + -v.decay*x by ring,Complex.exp_add];ring
theorem eval_bound {u : RitzMode} {n : ℕ} {rate : ℝ} (hu : u.Good n rate) (x : ℝ) (j : ℕ) :
    ‖u.eval x j‖≤‖u.coeff‖*((101/100:ℝ)*n)^j*Real.exp (-(n:ℝ)*rate*x) := by
  simp only [eval,norm_mul,norm_pow,norm_neg,Complex.norm_exp]
  rw [show (-u.decay*(x:ℂ)).re = -(n:ℝ)*rate*x by simp [Complex.mul_re,hu.1]]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu.2 j) (norm_nonneg _)) (Real.exp_pos _).le

end RitzMode
end KS.Stability
