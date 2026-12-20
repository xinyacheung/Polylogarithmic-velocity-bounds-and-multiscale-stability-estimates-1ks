import KS.Stability.Flanks.WingVariancePower
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
open Set MeasureTheory Filter
namespace KS.Stability

/-- The actual asymmetric physical tests at inner width 8hV and outer
width 3rad/5 have a fixed variance price independent of the window. -/
theorem macro_flank_scheduled_variance_price (B₀ : ℝ) :
    ∃ B : ℝ,1≤B ∧ ∀ {V h a b : ℝ},1≤V → 0<h → 1≤h*V → a≤b →
    let T:=h*V^(1/6000:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    let ρ:=8*h*V
    let W:=3*rad/5
    let S:=2*V^(1-1/24000:ℝ)
    let S₁:=(ρ*(ρ⁻¹)^1+(W/4)*((W/4)⁻¹)^1)*(∫ x,|iteratedDeriv 1 Real.smoothTransition x|)
    let S₃:=(ρ*(ρ⁻¹)^3+(W/4)*((W/4)⁻¹)^3)*(∫ x,|iteratedDeriv 3 Real.smoothTransition x|)
    let D:=2*h*S*(V+V)
    b-a≤T → 40*h*V≤rad →
    4*(D*(4*W))+(b-a)*(4*((V+V)*(S₁+S₃)+(B₀*V^(2-1/1000:ℝ)+S^2/2)*(4*W)+D*(V+V)*S₁)+2*S^2*(4*W))
      ≤B*T*rad*V^(2-2/24000:ℝ) := by
  let c:=fun n : ℕ=>∫ x,|iteratedDeriv n Real.smoothTransition x|
  have pos (n : ℕ) : 0≤c n:=integral_nonneg (fun _=>abs_nonneg _)
  let K:=1+|B₀|+2*c 1+2*c 3
  have K1 : 1≤K:=by dsimp only [K];linarith only [abs_nonneg B₀,pos 1,pos 3]
  refine ⟨512*K,by linarith only [K1],?_⟩
  intro V h a b V1 hp hV ab T rad ρ W S S₁ S₃ D dur wide
  have I : 1≤ρ:=by change 1≤8*h*V;linarith only [hV]
  have O : 1≤W/4:=by change 1≤(3*rad/5)/4;linarith only [wide,hV]
  have unit {x : ℝ} (one : 1≤x) : x*(x⁻¹)^1=1 ∧ x*(x⁻¹)^3≤1:=by
    have xp:=zero_lt_one.trans_le one
    have ii : 0≤x⁻¹:=inv_nonneg.mpr xp.le
    have cap : x⁻¹≤1:=inv_le_one_of_one_le₀ one
    have red : x*(x⁻¹)^3=(x⁻¹)^2:=by field_simp
    exact ⟨by rw [pow_one,mul_inv_cancel₀ xp.ne'],red.trans_le (pow_le_one₀ ii cap)⟩
  have A₁ : S₁≤K:=by
    change (ρ*(ρ⁻¹)^1+(W/4)*((W/4)⁻¹)^1)*c 1≤K
    rw [(unit I).1,(unit O).1];dsimp only [K];linarith only [pos 3,abs_nonneg B₀]
  have A₃ : S₃≤K:=by
    have cap:=mul_le_mul_of_nonneg_right (add_le_add (unit I).2 (unit O).2) (pos 3)
    change (ρ*(ρ⁻¹)^3+(W/4)*((W/4)⁻¹)^3)*c 3≤K
    dsimp only [K];linarith only [cap,pos 1,abs_nonneg B₀]
  have Bp : B₀≤K:=by dsimp only [K];linarith only [le_abs_self B₀,pos 1,pos 3]
  exact macro_flank_wing_variance_power V1 hp hV K1 (sub_nonneg.mpr ab)
    (mul_le_mul_of_nonneg_right Bp (Real.rpow_nonneg (zero_le_one.trans V1) _)) A₁ A₃ dur
end KS.Stability
