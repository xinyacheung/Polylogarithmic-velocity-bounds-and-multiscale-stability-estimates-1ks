import KS.Stability.ShockProfiles.SeriesActualRecursion
open Complex
namespace KS.Stability
theorem shock_series_cubic_factor {ε r : ℝ} (ep : 0≤ε) (root : r^3+ε*r=1) (b : ℂ) :
    let h := Real.sqrt (3*r^2+4*ε)/2
    let z : ℂ := ⟨r/2,h⟩
    1+b^3+(ε:ℂ)*b=(b+(r:ℂ))*(b-z)*(b-star z) := by
  intro h z
  have hs : h^2=(3*r^2+4*ε)/4 := by dsimp only [h];rw [div_pow,Real.sq_sqrt (by positivity)];norm_num
  have pair : z+star z=(r:ℂ) := by apply Complex.ext <;> simp [z]
  have prod : z*star z=((r^2+ε:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [z,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> nlinarith
  have eqC : (r:ℂ)^3+(ε:ℂ)*(r:ℂ)=1 := by exact_mod_cast root
  calc _ = (b+(r:ℂ))*(b^2-(r:ℂ)*b+((r^2+ε:ℝ):ℂ)) := by push_cast;linear_combination -eqC
         _ = _ := by rw [←pair,←prod];ring

/-- The three exact factors of the spatial cubic give certified
small-degree divisor bounds without interval software. -/
theorem shock_series_factored_denominator {ε r : ℝ} (ep : 0≤ε) (rl : 99/100≤r)
    (root : r^3+ε*r=1) (N J : ℝ) :
    let h := Real.sqrt (3*r^2+4*ε)/2
    let b : ℂ := ⟨N*r/2,J*h⟩
    4*(49/200:ℝ)^3*((N+2)^2+3*J^2)*((N-1)^2+3*(J-1)^2)*((N-1)^2+3*(J+1)^2)≤
      ‖2*(1+b^3+(ε:ℂ)*b)‖^2 := by
  intro h b
  let z : ℂ := ⟨r/2,h⟩
  have hs : h^2=(3*r^2+4*ε)/4 := by dsimp only [h];rw [div_pow,Real.sq_sqrt (by positivity)];norm_num
  have factor := shock_series_cubic_factor ep root b
  have r2 : 49/200≤r^2/4 := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) rl 2]
  have h2 : 3*(49/200:ℝ)≤h^2 := by linarith
  have lower (x y : ℝ) : (49/200:ℝ)*(x^2+3*y^2)≤(x*r/2)^2+(y*h)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left r2 (sq_nonneg x),mul_le_mul_of_nonneg_left h2 (sq_nonneg y)]
  have en (w : ℂ) : ‖w‖^2=w.re^2+w.im^2 := by simpa only [Complex.normSq_apply,pow_two] using Complex.sq_norm w
  have A : (49/200:ℝ)*((N+2)^2+3*J^2)≤‖b+(r:ℂ)‖^2 := by
    rw [en];simp only [b,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    nlinarith only [lower (N+2) J]
  have P : (49/200:ℝ)*((N-1)^2+3*(J-1)^2)≤‖b-z‖^2 := by
    rw [en];simp only [b,z,Complex.sub_re,Complex.sub_im];nlinarith only [lower (N-1) (J-1)]
  have Q : (49/200:ℝ)*((N-1)^2+3*(J+1)^2)≤‖b-star z‖^2 := by
    rw [en];simp [b,z];nlinarith only [lower (N-1) (J+1)]
  have ap : 0≤(49/200:ℝ)*((N+2)^2+3*J^2) := by positivity
  have pp : 0≤(49/200:ℝ)*((N-1)^2+3*(J-1)^2) := by positivity
  have qp : 0≤(49/200:ℝ)*((N-1)^2+3*(J+1)^2) := by positivity
  have tri := mul_le_mul (mul_le_mul A P pp (sq_nonneg _)) Q qp (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [factor];simp only [norm_mul,Complex.norm_ofNat,mul_pow]
  nlinarith only [tri]

end KS.Stability
