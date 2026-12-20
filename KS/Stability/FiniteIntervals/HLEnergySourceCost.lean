import KS.Stability.FiniteIntervals.HLEnergyCutoff
open Set
namespace KS.Stability
/-- Upper bound for the tested nonlinear square-energy source. All positive
derivative terms use only the old first spatial derivative bound. -/
theorem finite_HL_energy_source_cost {k₀ k₁ k₂ k₄ u u₁ u₂ ν η C J z : ℝ}
    (c0 : 0≤k₀) (c0' : k₀≤C) (c1 : |k₁|≤C) (c2 : |k₂|≤C) (c4 : |k₄|≤C)
    (hu : |u|≤2) (hj : |u₁|≤J) (nv : ν∈Icc (0:ℝ) 1) (nh : η∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let B := -ν*k₀*u₂^2+2*ν*k₂*u₁^2-ν*k₄*u^2/2+η*k₀*u₁^2-η*k₂*u^2/2+k₁*u^3/3
    k₀*u^2/4+z*B≤2*C*u^2+C*(2*ν+η)*J^2 := by
  intro B
  have nv₀ := nv.1
  have nh₀ := nh.1
  have Cn := c0.trans c0'
  have sq : u₁^2≤J^2 := by
    simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hj)).mpr hj)
  have mult (x : ℝ) (hx : x≤C) : x*u₁^2≤C*J^2 :=
    (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left sq Cn)
  have disp := mul_nonneg (mul_nonneg nv.1 c0) (sq_nonneg u₂)
  have j2 := mul_le_mul_of_nonneg_left (mult k₂ ((le_abs_self _).trans c2)) nv.1
  have j0 := mul_le_mul_of_nonneg_left (mult k₀ c0') nh.1
  have uu (x : ℝ) (hx : -C≤x) (w : ℝ) (hw : w∈Icc (0:ℝ) 1) : -(w*x*u^2)≤C*u^2 := by
    have H := mul_le_mul_of_nonneg_left (show -x≤C by linarith only [hx]) hw.1
    have J := mul_le_of_le_one_left Cn hw.2
    nlinarith only [mul_le_mul_of_nonneg_right (H.trans J) (sq_nonneg u)]
  have q4 := uu k₄ (abs_le.mp c4).1 ν nv
  have q2 := uu k₂ (abs_le.mp c2).1 η nh
  have conv : k₁*u^3≤2*C*u^2 := by
    have Z : k₁*u≤C*2 := (le_abs_self (k₁*u)).trans (by rw [abs_mul]; exact mul_le_mul c1 hu (abs_nonneg _) Cn)
    nlinarith only [mul_le_mul_of_nonneg_right Z (sq_nonneg u)]
  let M := (5/3:ℝ)*C*u^2+C*(2*ν+η)*J^2
  have bn : B≤M := by dsimp [B,M]; linarith only [disp,j2,j0,q4,q2,conv,show 0≤C*u^2 by positivity]
  have mn : 0≤M := by dsimp [M]; positivity
  have zB := (mul_le_mul_of_nonneg_left bn hz.1).trans (mul_le_of_le_one_left mn hz.2)
  have cutoff := mul_le_mul_of_nonneg_right c0' (sq_nonneg u)
  dsimp only [M] at zB
  linarith only [zB,cutoff,show 0≤C*u^2 by positivity]
end KS.Stability
