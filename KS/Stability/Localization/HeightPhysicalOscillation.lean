import KS.Stability.Localization.HeightPhysicalModulus
open Set MeasureTheory SchwartzMap Filter
namespace KS.Stability
/-- Fixed-box oscillation chosen before the physical initial data,
including receivers arbitrarily close to the terminal time. -/
theorem local_height_physical_oscillation (M : ℝ) (hM : 0≤M) :
    ∃ O : ℝ,0<O ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ),0<L → a≤b → b-a≤1 →
    (∀ t∈Icc a b,0<epoch+r^4*(L*t)) → |(L^3)⁻¹|≤1 → |r^2/L|≤1 →
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    (∀ t∈Icc a b,(∫ y in (-1:ℝ)..1,(U t y)^2)≤M) →
    ∀ t∈Icc a b,∀ c∈Icc (-(1/2):ℝ) (1/2),|H t c-H a 0|≤O := by
  obtain ⟨D,hd,rule⟩ := local_height_physical_modulus (1/16) (by norm_num) (by norm_num)
  let K := 3*D*(2+M)
  have kp : 0≤K := by dsimp [K]; positivity
  let O := 1+3*Real.sqrt M+K
  refine ⟨O,by dsimp only [O]; positivity,?_⟩
  intro φ hφ p epoch x₀ r L a b lp ab short pos nv et U H mass t ht c hc
  have P := rule φ hφ p epoch x₀ r L a t M c lp ht.1
    (fun s hs => pos s ⟨hs.1,hs.2.trans ht.2⟩) nv et hc (fun s hs => mass s ⟨hs.1,hs.2.trans ht.2⟩)
  have x : c∈Icc (-1:ℝ) 1 := ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
  have A := local_height_space_mass φ hφ p epoch x₀ r L a lp (pos a ⟨le_rfl,ab⟩) c x 0 (by constructor <;> norm_num)
  have ac : |c-0|≤1 := by rw [sub_zero]; exact abs_le.mpr x
  have j := A.trans (mul_le_mul (Real.sqrt_le_sqrt ac) (Real.sqrt_le_sqrt (mass a ⟨le_rfl,ab⟩)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simp only [Real.sqrt_one,one_mul] at j
  have sch : Real.sqrt (2*(1/16:ℝ))≤1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one,by norm_num⟩
  change |H t c-H a c|≤2*Real.sqrt (2*(1/16:ℝ))*Real.sqrt M+(t-a)*K at P
  change |H a c-H a 0|≤Real.sqrt M at j
  dsimp only [O]
  nlinarith only [abs_sub_le (H t c) (H a c) (H a 0),P,j,
    mul_le_mul_of_nonneg_right sch (Real.sqrt_nonneg M),
    mul_le_mul_of_nonneg_right (show t-a≤1 by linarith only [ht.2,short]) kp]
end KS.Stability