import KS.Stability.FiniteIntervals.HLActualLower
import KS.Stability.FiniteIntervals.HLProtectedLowerData
import KS.Stability.FiniteIntervals.HLLowerNaturalRate
import KS.Stability.FiniteIntervals.HLLowerCoordinate
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform finite Hopf–Lax lower comparison for every positive birth age
on the same old physical interval and in the original parent frame. -/
theorem finite_HL_physical_all_age_lower :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch s u v x r τ : ℝ), 0<r → r^2≤1 → 0<τ → 0<s-4*r^4 →
      x∈Ioo (u+2*r*τ) (v-2*r*τ) →
      let b := s+r^4*τ
      let H := physicalKSGalileanHeight φ hφ p epoch
      (∀ t∈Icc (s-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤(r^3)⁻¹) →
      r^2*(finiteProtectedHLValue (H s) u v (r^4*τ) x-H b x)≤
        C*(Real.sqrt (τ*Real.log (2+τ))+(r^2)^2*τ) := by
  obtain ⟨R,R4,data⟩ := finite_HL_protected_lower_data
  obtain ⟨K,Z,k1,z1,rule⟩ := finite_HL_actual_lower R R (by linarith only [R4]) R4 le_rfl
  let C := 5*Real.sqrt (3*Z*K)+256*K
  have C1 : 1≤C := by dsimp [C]; linarith only [Real.sqrt_nonneg (3*Z*K),k1]
  refine ⟨C,C1,?_⟩
  intro φ hφ p epoch s u v x r τ hr hr₁ hτ past hx b H old
  let L := max 1 τ
  let β := τ/L
  let l := (u-x)/(r*L)
  let h := (v-x)/(r*L)
  let xx := p*(s-epoch)+x
  have l1 : 1≤L := le_max_left ..
  have lp := zero_lt_one.trans_le l1
  have wp := mul_pos hr lp
  have bp : 0<β := div_pos hτ lp
  have b1 : β≤1 := (div_le_one lp).mpr (le_max_right ..)
  have hs := past.trans_le (sub_le_self s (by positivity))
  have age : L*β=τ := by dsimp [β]; field_simp
  have time (t : ℝ) (ht : t∈Icc (0:ℝ) β) : s+r^4*(L*t)∈Icc s b := by
    have D := mul_le_mul_of_nonneg_left ht.2 lp.le
    rw [age] at D
    exact ⟨le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr.le 4) (mul_nonneg lp.le ht.1)),add_le_add_right (mul_le_mul_of_nonneg_left D (pow_nonneg hr.le 4)) _⟩
  have space (z : ℝ) (hz : z∈Icc l h) : x+r*(L*z)∈Icc u v := by
    have left := (div_le_iff₀ wp).mp hz.1
    have right := (le_div_iff₀ wp).mp hz.2
    exact ⟨by nlinarith only [left],by nlinarith only [right]⟩
  have gap : (0:ℝ)∈Ioo (l+2*(β-0)) (h-2*(β-0)) := by
    have left : l< -(2*β) := (div_lt_iff₀ wp).mpr (by nlinarith only [hx.1,congrArg (fun z : ℝ => r*z) age])
    have right : 2*β<h := (lt_div_iff₀ wp).mpr (by nlinarith only [hx.2,congrArg (fun z : ℝ => r*z) age])
    exact ⟨by linarith only [left],by linarith only [right]⟩
  have uv : u≤v := by nlinarith only [hx.1,hx.2,mul_nonneg hr.le hτ.le]
  have g := data φ hφ p epoch s b u v x r L hr hr₁ lp past old
  have M := rule φ hφ (p:=p) (epoch:=s) (x₀:=xx) (r:=r) (L:=L) (a:=0) (b:=β) (l:=l) (h:=h) (x:=0)
    l1 hr₁ bp (by linarith only [b1]) gap
    (fun t ht => hs.trans_le (time t ht).1) (fun t ht z hz => g t z (time t ht) (space z hz))
  rw [sub_zero] at M
  have weighted := mul_le_mul_of_nonneg_left M lp.le
  let F := finiteProtectedHLSlowHeight φ hφ p s xx r L
  have coord := finite_HL_lower_coordinate φ hφ p epoch s u v x r L τ hr lp hτ hs uv
  change L*(finiteProtectedHLValue (F 0) l h β 0-F β 0)=_ at coord
  rw [←coord]
  exact weighted.trans (finite_HL_lower_natural_rate (r:=r) k1 z1 hτ)
end KS.Stability