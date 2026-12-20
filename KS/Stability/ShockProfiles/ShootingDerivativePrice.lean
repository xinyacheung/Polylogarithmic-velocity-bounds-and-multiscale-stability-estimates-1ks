import KS.Stability.ShockProfiles.ShootingDirection
import KS.Stability.ShockProfiles.SeriesTrueAllDegrees
open Complex Finset
namespace KS.Stability
theorem shock_series_shooting_layer_price (ε : ℝ) (z ζ η : ℂ) (j n : ℕ)
    (cap : ‖z‖≤1.01) (initial : ‖ζ‖≤1/2) (unit : ‖η‖≤1) :
    ‖shockShotDerivative ε z ζ η j n‖≤
      shockRowMass (shockCoefficients ε z) n*(1.01*((n:ℝ)+1))^j*(2*((n:ℝ)+1)) := by
  apply (norm_sum_le ..).trans
  dsimp only [shockRowMass];simp only [sum_mul]
  apply sum_le_sum;intro k _
  have K : k.val≤n+1 := by have := k.isLt;omega
  have iv : (k.val:ℝ)+((n+1-k.val:ℕ):ℝ)=(n:ℝ)+1 := by push_cast [Nat.cast_sub K];ring
  have bn : ‖shockMode z n k‖≤1.01*((n:ℝ)+1) := by
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_natCast,norm_star];rw [←iv]
    nlinarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg k.val : (0:ℝ)≤k.val),
      mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (n+1-k.val) : (0:ℝ)≤(n+1-k.val:ℕ))]
  have price := shock_shooting_monomial_bound ζ η k.val (n+1-k.val) initial unit
  rw [iv,show k.val+(n+1-k.val)=n+1 by omega] at price
  simp only [norm_mul,norm_neg,norm_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bn j) (norm_nonneg _)) price
    (norm_nonneg _) (by positivity)).trans_eq
  ring
theorem shock_series_shooting_derivative_tail (ε : ℝ) (z ζ η : ℂ) (N j : ℕ)
    (cap : ‖z‖≤1.01) (initial : ‖ζ‖≤1/2) (unit : ‖η‖≤1)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (mp : 0<N) (ratio : (1+1/(N:ℝ))^(j+1)/5<1) :
    let G := fun i : ℕ=>shockShotDerivative ε z ζ η j (N+i-1)
    Summable G ∧ ‖∑' i,G i‖≤2*((1.01:ℝ)*(N:ℝ))^(j+1)*(1/5:ℝ)^(N-1)/(1-(1+1/(N:ℝ))^(j+1)/5) := by
  intro G
  let V := fun i => (2:ℂ)⁻¹*G i
  have H := shock_series_derivative_tail N (j+1) mp 1.01 (by norm_num) V (by
    intro i
    let n := N+i-1
    have nf : (n:ℝ)+1=(N:ℝ)+(i:ℝ) := by exact_mod_cast (show n+1=N+i by dsimp [n];omega)
    have h := (shock_series_shooting_layer_price ε z ζ η j n cap initial unit).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mass n) (by positivity)) (by positivity))
    change ‖(2:ℂ)⁻¹*_‖≤_;rw [norm_mul,norm_inv,Complex.norm_ofNat]
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2⁻¹ by norm_num)
    apply h'.trans
    rw [nf,pow_succ]
    have nn : 0≤(N:ℝ)+i := by positivity
    nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg (show (0:ℝ)≤1.01*((N:ℝ)+i) by positivity) j) (pow_nonneg (by norm_num : (0:ℝ)≤1/5) n)) nn]) ratio
  have id (i : ℕ) : (2:ℂ)*V i=G i := by dsimp only [V];ring
  have sum : Summable G := by simpa only [id] using H.1.mul_left (2:ℂ)
  have val := H.1.tsum_mul_left (2:ℂ)
  simp only [id] at val
  refine ⟨sum,?_⟩
  rw [val,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left H.2 (by norm_num : (0:ℝ)≤2)).trans_eq
  ring

end KS.Stability