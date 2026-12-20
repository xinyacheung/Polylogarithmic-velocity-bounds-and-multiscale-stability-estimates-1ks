import KS.Stability.Estimates.AmplitudeMaterialBudget
namespace KS.Stability

/-- The factor two from differentiating the forward squared energy is
included. Curvature and the original nonnegative material term fund the
raw-jet debit, with no division by a gap or its size. -/
theorem actual_forward_raw_graph_budget
    (spatial pressure mass curv material geometry coeff raw k C Γ₀ : ℝ)
    (hm : 0≤mass) (hd : 0≤curv) (ha : 0≤material) (hg : 0≤geometry)
    (hk : 1≤k) (hC : 0≤C)
    (hs : spatial≤(-5/16:ℝ)*curv+coeff+4*mass)
    (hp : pressure≤ -material/4-geometry+Γ₀*(k^4*mass))
    (hc : coeff≤material/8+C*(k^4*mass))
    (hr : raw≤6*curv+9*mass+4*coeff) :
    2*(spatial+pressure)+(k^4*mass+raw)/16≤
      (2*(Γ₀+2*C+5)*k^4)*mass := by
  have hm' := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) hk) hm
  have hC' : 0≤C*(k^4*mass) := mul_nonneg hC (mul_nonneg (by positivity) hm)
  rw [one_mul] at hm'
  let N := k^4*mass
  change mass≤N at hm'
  change 0≤C*N at hC'
  change pressure≤ -material/4-geometry+Γ₀*N at hp
  change coeff≤material/8+C*N at hc
  have K : 0≤N := hm.trans hm'
  have expr (N' S' C' : ℝ) (hN' : 0≤N') (hm' : mass≤N') (hC' : 0≤C')
      (hp : pressure≤ -material/4-geometry+S') (hc : coeff≤material/8+C') :
      2*(spatial+pressure)+(N'+raw)/16≤2*S'+4*C'+10*N' := by
    linarith only [hs,hp,hc,hr,hd,ha,hg,hm',hC',hN']
  calc
    _ ≤ 2*(Γ₀*N)+4*(C*N)+10*N := expr N (Γ₀*N) (C*N) K hm' hC' hp hc
    _ = _ := by dsimp only [N]; ring

/-- The original shell uses the sum of three raw norms, with the
first and second spatial derivatives in physical coordinates. -/
theorem actual_forward_shell_three_norms_budget (f f₁ f₂ k P : ℝ)
    (hk : 1≤k) (hP : 192≤P) :
    (f+f₁+f₂)^2/P≤(k^4*f^2+f₁^2+f₂^2)/16 := by
  have hP0 : 0<P := lt_of_lt_of_le (by norm_num) hP
  apply (div_le_iff₀ hP0).mpr
  have hk4 := one_le_pow₀ (n:=4) hk
  have hf := mul_le_mul_of_nonneg_right hk4 (sq_nonneg f)
  rw [one_mul] at hf
  let X := k^4*f^2+f₁^2+f₂^2
  have xp : 0≤X := by dsimp [X]; positivity
  have HX : 192*(X/16)≤(X/16)*P := by
    calc
      192*(X/16) ≤ P*(X/16) := mul_le_mul_of_nonneg_right hP (div_nonneg xp (by norm_num))
      _ = (X/16)*P := mul_comm _ _
  dsimp only [X] at HX
  nlinarith only [HX,hf,sq_nonneg (f-f₁),sq_nonneg (f-f₂),sq_nonneg (f₁-f₂),sq_nonneg f,sq_nonneg f₁,sq_nonneg f₂]

end KS.Stability
