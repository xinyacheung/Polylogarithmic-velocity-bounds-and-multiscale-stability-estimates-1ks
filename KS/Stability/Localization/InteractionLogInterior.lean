import KS.Stability.Localization.InteractionPhysicalInterior
import KS.Stability.Localization.InteractionLogDepth
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform local bending and cubic on a physical parent with only
logarithmic old spatial collar. The output constants precede the orbit,
the derivative cap, the history and its center. -/
theorem local_interaction_log_interior :
    ∃ C M : ℝ,1≤C ∧ 1≤M ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B A : ℝ),
    a≤b → 1≤B → 1≤A → b-a≤B^(3/2:ℝ) → r^2*(2*B)^(3/4:ℝ)≤1 →
    (∀ t∈Icc a b,0<epoch+r^4*t) →
    let W := C*B*(1+Real.log (2+A+B))
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    let j := fun t x => deriv (deriv (u t)) x
    (∀ t∈Icc a b,∀ z,|z-c|≤W → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ t∈Icc a b,∀ x,|x-c|≤W → |u t x|≤A ∧ |j t x|≤A) →
    (∫ t in a..b,∫ x in c-B..c+B,(j t x)^2)≤M ∧ B⁻¹*(∫ t in a..b,∫ x in c-B..c+B,|u t x|^3)≤M := by
  obtain ⟨α,P,ap,p1,pay⟩ := local_interaction_physical_interior
  obtain ⟨L,l1,depth⟩ := local_interaction_log_depth α ap.le
  let M := (1+α⁻¹)*(2*P+1)
  have p0 := zero_le_one.trans p1
  have invp := inv_nonneg.mpr ap.le
  have wp : 0≤2*P+1 := by linarith only [p1]
  have low : 2*P+1≤M := by dsimp only [M]; nlinarith only [mul_nonneg invp wp]
  have high : (2*P+1)/α≤M := by dsimp only [M]; rw [div_eq_mul_inv]; nlinarith only [wp]
  refine ⟨11*L+1,M,by linarith only [l1],by linarith only [p1,low],?_⟩
  intro φ hφ p epoch x₀ r a b c B A ab b1 a1 hist anti pos W u j mass cap
  have bp := zero_lt_one.trans_le b1
  have hlog : 0≤Real.log (2+A+B) := Real.log_nonneg (by linarith only [a1,b1])
  obtain ⟨n,small,layers⟩ := depth a1 b1 (sub_nonneg.mpr ab) hist
  have room : (n:ℝ)*(11*B)+B≤W := by
    dsimp only [W]
    nlinarith only [mul_le_mul_of_nonneg_right layers bp.le,mul_nonneg bp.le hlog]
  have H := pay φ hφ p epoch x₀ r a b c B A n ab b1 hist anti (zero_le_one.trans a1) pos
    (fun t ht z hz => mass t ht z (by linarith only [hz,room,bp])) (fun t ht x hx => cap t ht x (hx.trans room))
  have p := (div_le_one (by positivity : 0<(2:ℝ)^n)).mpr small
  let D := ∫ t in a..b,∫ x in c-B..c+B,(j t x)^2
  let K := B⁻¹*(∫ t in a..b,∫ x in c-B..c+B,|u t x|^3)
  have dn : 0≤D := intervalIntegral.integral_nonneg ab (fun t _ => intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => sq_nonneg _))
  have kn : 0≤K := mul_nonneg (inv_nonneg.mpr bp.le) (intervalIntegral.integral_nonneg ab (fun t _ =>
    intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => pow_nonneg (abs_nonneg _) _)))
  change K+α*D≤_ at H
  have F : K+α*D≤2*P+1 := by linarith only [H,p]
  refine ⟨?_ ,?_⟩
  · apply (le_div_iff₀ ap |>.mpr ?_).trans high
    nlinarith only [F,kn]
  · change K≤M; exact (by linarith only [F,mul_nonneg ap.le dn] : K≤2*P+1).trans low
end KS.Stability