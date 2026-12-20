import KS.Stability.Reverse.JointSchurFreeMargin
open Complex
namespace KS.Stability

/-- Uniform non-resonance of every high stable-manifold mode of the true KS
travelling-wave ODE, including the diffusion slot εb of its denominator. -/
theorem reverse_joint_stable_mode_denominators
    {ε : ℝ} (e0 : 0≤ε) (e1 : ε≤1/100) :
    ∃ r : ℝ, 99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    ∀ k l : ℕ, 5≤k+l →
      let h := Real.sqrt (3*r^2+4*ε)/2
      let z : ℂ := ⟨r/2,h⟩
      let b := (k:ℂ)*z+(l:ℂ)*star z
      5*((k+l:ℕ):ℝ)-5≤‖2*(1+b^3+(ε:ℂ)*b)‖ := by
  let f : ℝ → ℝ := fun x => x^3+ε*x
  have E : (1:ℝ)∈Set.Icc (f (99/100)) (f 1) := by
    constructor <;> dsimp [f] <;> nlinarith
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc (show (99/100:ℝ)≤1 by norm_num)
    (show ContinuousOn f _ by fun_prop) E
  refine ⟨r,hr.1,hr.2,hroot,?_⟩
  intro k l n h z b
  let N := ((k+l:ℕ):ℝ)
  have n5 : 5≤N := by dsimp only [N]; exact_mod_cast n
  have rp : 0≤r := by linarith [hr.1]
  have sp := Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity)
  have zn : ‖z‖≤1.01 := by
    have eq := Complex.sq_norm z
    change ‖z‖^2=(r/2)*(r/2)+h*h at eq
    dsimp [h] at eq
    nlinarith [sq_nonneg (1-r), mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤1+r by positivity),norm_nonneg z]
  have Z : ‖star z‖≤1.01 := by simpa using zn
  have hi : ‖b‖≤1.01*N := by
    have up := norm_add_le ((k:ℂ)*z) ((l:ℂ)*star z)
    simp only [norm_mul,Complex.norm_natCast] at up
    change ‖((k:ℂ)*z+(l:ℂ)*star z)‖≤1.01*((k+l:ℕ):ℝ)
    push_cast
    nlinarith only [up,mul_le_mul_of_nonneg_left zn (Nat.cast_nonneg k : (0:ℝ)≤k),
      mul_le_mul_of_nonneg_left Z (Nat.cast_nonneg l : (0:ℝ)≤l)]
  have lo : 0.49*N≤‖b‖ := by
    have low := Complex.re_le_norm b
    change _≤‖b‖
    simp [b,z,Complex.mul_re] at low
    change (k:ℝ)*(r/2)+(l:ℝ)*(r/2)≤‖b‖ at low
    dsimp only [N]
    push_cast
    nlinarith only [low,mul_nonneg (show 0≤r-0.98 by linarith [hr.1])
      (show 0≤(k:ℝ)+l by positivity)]
  have tri := norm_add_le (-(1+(ε:ℂ)*b)) (1+b^3+(ε:ℂ)*b)
  have canon : -(1+(ε:ℂ)*b)+(1+b^3+(ε:ℂ)*b)=b^3 := by ring
  rw [canon, norm_neg, norm_pow] at tri
  have ux := norm_add_le (1:ℂ) ((ε:ℂ)*b)
  rw [norm_one, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e0] at ux
  have eu := mul_le_mul e1 hi (norm_nonneg _) (by norm_num : (0:ℝ)≤1/100)
  have cb := pow_le_pow_left₀ (show 0≤0.49*N by positivity) lo 3
  have hN := mul_nonneg (sq_nonneg (N-5)) (show 0≤N+10 by linarith)
  change 5*N-5≤_
  rw [norm_mul]
  norm_num only [Complex.norm_ofNat]
  nlinarith only [tri,ux,eu,cb,hN,n5]

end KS.Stability


