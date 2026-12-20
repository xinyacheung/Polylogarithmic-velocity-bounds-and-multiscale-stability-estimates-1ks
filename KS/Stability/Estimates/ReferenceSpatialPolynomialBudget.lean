import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KS.Stability

/-- Weak and bad cells use the same normalized spatial jets. This
estimate charges the real parameter error in the two spatial
polynomials, leaving the frozen signed potential untouched. -/
theorem reference_spatial_polynomial_error (f V J : ℕ → ℝ) (A B ε : ℝ)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ i, |f i| ≤ A) (hv : ∀ i, |V i| ≤ B) (hj : ∀ i, |J i| ≤ B)
    (he : ∀ i, |V i-J i| ≤ ε) :
    let B₂ := fun X : ℕ → ℝ => f 1*X 2+f 2*(X 1)^2
    let B₄ := fun X : ℕ → ℝ => f 1*X 4+4*f 2*X 1*X 3+3*f 2*(X 2)^2+
      6*f 3*(X 1)^2*X 2+f 4*(X 1)^4
    |B₂ V-B₂ J| ≤ 3*A*B*ε ∧ |B₄ V-B₄ J| ≤ 37*A*B^3*ε := by
  dsimp only
  have B0 : 0 ≤ B := zero_le_one.trans hB
  have m (x x' y y' p q Ex Ey : ℝ) (hx : |x-x'| ≤ Ex) (hy : |y-y'| ≤ Ey)
      (hp : |x'| ≤ p) (hq : |y| ≤ q) (hE : 0 ≤ Ex) :
      |x*y-x'*y'| ≤ Ex*q+p*Ey := by
    rw [show x*y-x'*y' = (x-x')*y+x'*(y-y') by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul hx hq (abs_nonneg _) hE)
      (mul_le_mul hp hy (abs_nonneg _) ((abs_nonneg _).trans hp))
  have h2 (i j : ℕ) : |V i*V j-J i*J j| ≤ 2*B*ε :=
    (m _ _ _ _ B B ε ε (he i) (he j) (hj i) (hv j) hε).trans_eq (by ring)
  have hJ2 (i j : ℕ) : |J i*J j| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hj i) (hj j) (abs_nonneg _) B0
  have hV2 (i j : ℕ) : |V i*V j| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hv i) (hv j) (abs_nonneg _) B0
  have h3 (i j k : ℕ) : |(V i*V j)*V k-(J i*J j)*J k| ≤ 3*B^2*ε :=
    (m _ _ _ _ (B^2) B (2*B*ε) ε (h2 i j) (he k) (hJ2 i j) (hv k) (by positivity)).trans_eq (by ring)
  have h4 (i j k l : ℕ) :
      |(V i*V j)*(V k*V l)-(J i*J j)*(J k*J l)| ≤ 4*B^3*ε :=
    (m _ _ _ _ (B^2) (B^2) (2*B*ε) (2*B*ε) (h2 i j) (h2 k l)
      (hJ2 i j) (hV2 k l) (by positivity)).trans_eq (by ring)
  have hF (i : ℕ) (Z C : ℝ) (hZ : |Z| ≤ C) : |f i*Z| ≤ A*C := by
    rw [abs_mul]
    exact mul_le_mul (hf i) hZ (abs_nonneg _) hA
  have scale (k Z C : ℝ) (hk : 0 ≤ k) (hz : |Z| ≤ C) : |k*Z| ≤ k*C := by
    rw [abs_mul,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hz hk
  have hs (x y a b : ℝ) (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
    (abs_add_le x y).trans (add_le_add hx hy)
  have hB2 : B^2 ≤ B^3 := pow_le_pow_right₀ hB (by norm_num)
  have hB3 : B ≤ B^3 := by simpa only [pow_one] using
    (pow_le_pow_right₀ hB (show (1 : ℕ) ≤ 3 by norm_num))
  have hB4 : 1 ≤ B^3 := one_le_pow₀ hB
  constructor
  · rw [show f 1*V 2+f 2*(V 1)^2-(f 1*J 2+f 2*(J 1)^2) =
      f 1*(V 2-J 2)+f 2*(V 1*V 1-J 1*J 1) by ring]
    apply (hs _ _ _ _ (hF 1 _ _ (he 2)) (hF 2 _ _ (h2 1 1))).trans
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hε) hA
    nlinarith only [H]
  · have H := hs _ _ _ _
      (hs _ _ _ _
        (hs _ _ _ _
          (hs _ _ _ _ (hF 1 _ _ (he 4)) (scale 4 _ _ (by norm_num) (hF 2 _ _ (h2 1 3))))
          (scale 3 _ _ (by norm_num) (hF 2 _ _ (h2 2 2))))
        (scale 6 _ _ (by norm_num) (hF 3 _ _ (h3 1 1 2))))
      (hF 4 _ _ (h4 1 1 1 1))
    have hEqual :
        f 1*V 4+4*f 2*V 1*V 3+3*f 2*(V 2)^2+
          6*f 3*(V 1)^2*V 2+f 4*(V 1)^4-
          (f 1*J 4+4*f 2*J 1*J 3+3*f 2*(J 2)^2+
            6*f 3*(J 1)^2*J 2+f 4*(J 1)^4) =
        f 1*(V 4-J 4)+4*(f 2*(V 1*V 3-J 1*J 3))+3*(f 2*(V 2*V 2-J 2*J 2))+
          6*(f 3*((V 1*V 1)*V 2-(J 1*J 1)*J 2))+
          f 4*((V 1*V 1)*(V 1*V 1)-(J 1*J 1)*(J 1*J 1)) := by ring
    rw [hEqual]
    apply H.trans
    have e₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB4 hε) hA
    have e₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB3 hε) hA
    have e₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB2 hε) hA
    nlinarith only [e₁,e₂,e₃]


end KS.Stability
